#!/usr/bin/env python3
"""TLA+ Model Checking Helper CLI.

Zero-dependency Python 3.10+ stdlib utility for TLA+ specification analysis,
static pitfall linting, TLC counterexample trace diagnosis & state-diffing,
TLC .cfg generation, and distributed-systems TLA+ pattern scaffolding.

Subcommands:
    parse         Parse a .tla module and run static pitfall lints.
    explain-tlc   Parse TLC model checker logs, compute state-by-state diffs,
                  and diagnose root causes with concrete fixes.
    gen-cfg       Generate a ready-to-run TLC .cfg file and invariant/property
                  test templates from a .tla module.
    translate     Emit idiomatic TLA+ specification scaffolds & configs for
                  common distributed-systems patterns.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import tempfile
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

VERSION = "1.0.0"

# TLA+ reserved keywords that should never be treated as variable or operator names
TLA_KEYWORDS = frozenset({
    "ACTION", "ASSUME", "ASSUMPTION", "AXIOM", "BY", "CASE", "CHOOSE",
    "CONSTANT", "CONSTANTS", "COROLLARY", "DEF", "DEFINE", "DEFS", "DOMAIN",
    "ELSE", "ENABLED", "EXCEPT", "EXTENDS", "FALSE", "HAVE", "HIDE", "IF",
    "IN", "INSTANCE", "LAMBDA", "LEMMA", "LET", "LOCAL", "MODULE", "NEW",
    "OBVIOUS", "OMITTED", "ONLY", "OTHER", "PICK", "PROOF", "PROPOSITION",
    "PROVE", "QED", "RECURSIVE", "SF_", "STATE", "SUBSET", "SUFFICES",
    "TAKE", "TEMPORAL", "THEN", "THEOREM", "TRUE", "UNCHANGED", "UNION",
    "USE", "VARIABLE", "VARIABLES", "WF_", "WITH", "WITNESS",
})

DECL_KEYWORDS = frozenset({
    "EXTENDS", "CONSTANT", "CONSTANTS", "VARIABLE", "VARIABLES",
    "ASSUME", "ASSUMPTION", "AXIOM", "THEOREM", "LEMMA", "COROLLARY",
    "PROPOSITION", "INSTANCE", "RECURSIVE", "USE", "PROOF",
})

TYPE_INV_NAMES = frozenset({"TypeOK", "TypeInv", "TypeInvariant", "TypeCheck"})

INVARIANT_NAME_HINTS = (
    "inv", "invariant", "typeok", "safety", "safe", "mutex",
    "mutualexclusion", "consistent", "consistency", "unique",
    "single", "bounded", "bound", "valid", "monotonic", "nostale",
    "nolost", "fifo", "exactlyonce", "electionsafety", "voteonce",
    "commitrequires", "nonegative", "withinbounds", "ackimplies",
)


# ---------------------------------------------------------------------------
# Atomic File Writer
# ---------------------------------------------------------------------------

def atomic_write_text(path: Path, content: str) -> None:
    """Write text atomically via temp file + fsync + os.replace."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=str(path.parent), prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(content)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


# ---------------------------------------------------------------------------
# TLA+ Lexical Helpers & Parser
# ---------------------------------------------------------------------------

def strip_tla_comments(text: str) -> str:
    """Remove TLA+ line comments (\\*) and nested block comments (* ... *).

    Preserves all newline characters so original 1-based line numbers remain exact.
    Respects double-quoted string literals.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "(" and nxt == "*":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "*" and nxt == ")":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "(" and nxt == "*":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "\\" and nxt == "*":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def mask_strings(text: str) -> str:
    """Replace contents of double-quoted strings with spaces to avoid false identifier matches."""
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', text)


@dataclass
class OperatorDef:
    name: str
    params: list[str]
    line: int
    end_line: int
    is_local: bool
    body: str
    kind: str = "helper"
    primed_vars: list[str] = field(default_factory=list)
    unchanged_vars: list[str] = field(default_factory=list)
    temporal_ops: list[str] = field(default_factory=list)


@dataclass
class LintFinding:
    severity: str  # "error" | "warning" | "info"
    code: str
    line: int
    operator: str | None
    message: str
    fix: str


_MODULE_RE = re.compile(r"^\s*-{4,}\s*MODULE\s+([A-Za-z_][A-Za-z0-9_]*)\s*-{4,}\s*$")
_FOOTER_RE = re.compile(r"^\s*={4,}\s*$")
_DECL_START_RE = re.compile(
    r"^\s*(EXTENDS|CONSTANTS?|VARIABLES?|ASSUME|ASSUMPTION|AXIOM|THEOREM|LEMMA|COROLLARY|PROPOSITION|INSTANCE|RECURSIVE)\b(.*)$"
)
_OP_DEF_RE = re.compile(
    r"^(?P<indent>[ \t]*)(?P<local>LOCAL\s+)?"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_]*)"
    r"(?:\s*\((?P<params>[^)]*)\)|\s*\[(?P<fparams>[^\]]*)\])?"
    r"\s*==(?!=)(?P<rest>.*)$"
)


def _extract_identifiers_from_decl(raw: str) -> list[str]:
    """Parse comma-separated identifiers from EXTENDS / CONSTANTS / VARIABLES blocks."""
    # Remove operator arity markers like Op(_, _) -> Op
    cleaned = re.sub(r"\([^)]*\)", "", raw)
    # Remove comments or trailing punctuation
    items: list[str] = []
    for part in cleaned.split(","):
        tok = part.strip()
        if not tok:
            continue
        m = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)", tok)
        if m:
            ident = m.group(1)
            if ident not in TLA_KEYWORDS and ident not in items:
                items.append(ident)
    return items


def _find_temporal_ops(body: str) -> list[str]:
    masked = mask_strings(body)
    ops: list[str] = []
    if re.search(r"(?<!\[)\[\](?!\])", masked):
        ops.append("[]")
    if re.search(r"(?<!<)<>(?!>)", masked):
        ops.append("<>")
    if "~>" in masked:
        ops.append("~>")
    if re.search(r"\bWF_", masked):
        ops.append("WF_")
    if re.search(r"\bSF_", masked):
        ops.append("SF_")
    return ops


def _extract_tuple_alias(body: str, known_vars: set[str]) -> list[str] | None:
    """If an operator body is simply a tuple of variables (e.g. <<x, y, z>>), return them."""
    stripped = body.strip()
    m = re.fullmatch(r"<<\s*([^<>]+?)\s*>>", stripped, re.DOTALL)
    if not m:
        return None
    parts = [p.strip() for p in m.group(1).split(",") if p.strip()]
    if parts and all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", p) for p in parts):
        # Accept if at least one is a known var (or can resolve later)
        if not known_vars or any(p in known_vars for p in parts):
            return parts
    return None


def _extract_primed_vars(body: str) -> list[str]:
    masked = mask_strings(body)
    found: list[str] = []
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)'", masked):
        name = m.group(1)
        if name not in TLA_KEYWORDS and name not in found:
            found.append(name)
    return found


def _extract_unchanged_vars(body: str, aliases: dict[str, list[str]]) -> list[str]:
    """Extract all variables listed in UNCHANGED clauses (expanding tuple aliases)."""
    masked = mask_strings(body)
    raw_names: list[str] = []

    # UNCHANGED <<a, b, c>>
    for m in re.finditer(r"\bUNCHANGED\s*<<([^>]+)>>", masked, re.DOTALL):
        for item in m.group(1).split(","):
            tok = item.strip()
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", tok):
                raw_names.append(tok)

    # UNCHANGED ident (not followed by <<)
    for m in re.finditer(r"\bUNCHANGED\s+([A-Za-z_][A-Za-z0-9_]*)\b", masked):
        raw_names.append(m.group(1))

    # Expand aliases recursively with cycle guard
    expanded: list[str] = []

    def expand(name: str, seen: set[str]) -> None:
        if name in seen:
            return
        seen.add(name)
        if name in aliases:
            for sub in aliases[name]:
                expand(sub, seen)
        elif name not in expanded:
            expanded.append(name)

    for rn in raw_names:
        expand(rn, set())
    return expanded


def _split_top_conjuncts(body: str) -> list[str]:
    """Split a TLA+ body into top-level /\\ conjuncts (lightweight heuristic)."""
    lines = body.splitlines()
    chunks: list[str] = []
    current: list[str] = []
    for line in lines:
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith("/\\"):
            if current:
                chunks.append("\n".join(current))
            current = [stripped[2:].strip()]
        else:
            current.append(stripped)
    if current:
        chunks.append("\n".join(current))

    # Also split single-line `a /\ b /\ c` if no multiline bullet list was used
    if len(chunks) == 1 and "/\\" in chunks[0]:
        parts = [p.strip() for p in chunks[0].split("/\\") if p.strip()]
        if len(parts) > 1:
            return parts
    return chunks


def _has_enabling_guard(body: str, variables: set[str], constants: set[str], helper_names: set[str]) -> bool:
    """Return True if an action body contains an unprimed enabling guard or condition."""
    masked = mask_strings(body)
    # If action uses IF ... THEN or \E ... : or CASE, check if condition is unprimed
    if re.search(r"\b(?:IF|CASE)\b", masked):
        return True

    conjuncts = _split_top_conjuncts(masked)
    for conj in conjuncts:
        # Remove leading existential/universal quantifiers `\\E x \\in S :`
        core = re.sub(r"\\[EA]\s+[A-Za-z0-9_,\s]+\\in\s+[^:]+:\s*", "", conj).strip()
        if not core:
            continue
        # If the conjunct mentions UNCHANGED or primes, it's a state update (not a pure guard)
        # Exception: `v' = ...` has a prime; `x = 1` or `x \in S` has no prime!
        has_prime = bool(re.search(r"\b[A-Za-z_][A-Za-z0-9_]*'", core))
        has_unchanged = bool(re.search(r"\bUNCHANGED\b", core))
        if not has_prime and not has_unchanged:
            # Check that it actually references a variable, constant, comparison, or helper predicate
            if (
                re.search(r"(=|#|/=|<|>|<=|>=|\\in|\\notin|~|\bTRUE\b|\bFALSE\b)", core)
                or any(re.search(rf"\b{re.escape(v)}\b", core) for v in variables)
                or any(re.search(rf"\b{re.escape(h)}\b", core) for h in helper_names)
            ):
                return True
    return False


def _detect_duplicate_prime_assignments(body: str) -> list[str]:
    """Detect variables primed with `v' =` more than once in the same conjunction (without \\/ or IF)."""
    masked = mask_strings(body)
    # Skip if body contains disjunction or IF/CASE branches where same var is assigned in each branch
    if re.search(r"\\/|(?:\bIF\b)|(?:\bCASE\b)", masked):
        return []
    counts: dict[str, int] = {}
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)'\s*=", masked):
        v = m.group(1)
        counts[v] = counts.get(v, 0) + 1
    return sorted(v for v, c in counts.items() if c > 1)


def parse_tla_source(source: str, file_path: str = "<memory>") -> dict[str, Any]:
    """Parse a TLA+ module source string and run static pitfall lints."""
    stripped = strip_tla_comments(source)
    lines = stripped.splitlines()

    module_name: str | None = None
    header_line: int | None = None
    footer_line: int | None = None

    for idx, line in enumerate(lines, start=1):
        if header_line is None:
            m = _MODULE_RE.match(line)
            if m:
                module_name = m.group(1)
                header_line = idx
        elif footer_line is None:
            if _FOOTER_RE.match(line):
                footer_line = idx
                break

    start_idx = (header_line) if header_line is not None else 0
    end_idx = (footer_line - 1) if footer_line is not None else len(lines)

    extends: list[str] = []
    constants: list[str] = []
    variables: list[str] = []
    operators: list[OperatorDef] = []

    active_decl: str | None = None
    active_decl_buf: list[str] = []
    active_op: OperatorDef | None = None
    active_op_lines: list[str] = []
    let_depth = 0

    def flush_decl() -> None:
        nonlocal active_decl, active_decl_buf
        if active_decl is None:
            return
        text_block = " ".join(active_decl_buf)
        idents = _extract_identifiers_from_decl(text_block)
        if active_decl == "EXTENDS":
            for i in idents:
                if i not in extends:
                    extends.append(i)
        elif active_decl in ("CONSTANT", "CONSTANTS"):
            for i in idents:
                if i not in constants:
                    constants.append(i)
        elif active_decl in ("VARIABLE", "VARIABLES"):
            for i in idents:
                if i not in variables:
                    variables.append(i)
        active_decl = None
        active_decl_buf = []

    def flush_op(prev_line_no: int) -> None:
        nonlocal active_op, active_op_lines
        if active_op is not None:
            active_op.body = "\n".join(active_op_lines).strip()
            active_op.end_line = prev_line_no
            operators.append(active_op)
            active_op = None
            active_op_lines = []

    for line_no in range(start_idx + 1, end_idx + 1):
        line = lines[line_no - 1]
        sline = line.strip()

        # Skip horizontal separator rules inside modules (----)
        if re.fullmatch(r"-{4,}", sline):
            continue

        # Check top-level declaration keywords (indent == 0 or <= 1)
        decl_m = _DECL_START_RE.match(line)
        if decl_m and len(line) - len(line.lstrip(" \t")) == 0 and let_depth == 0:
            flush_decl()
            flush_op(line_no - 1)
            kw = decl_m.group(1)
            rest = decl_m.group(2)
            if kw in ("EXTENDS", "CONSTANT", "CONSTANTS", "VARIABLE", "VARIABLES"):
                active_decl = kw
                active_decl_buf = [rest]
            continue

        # Check top-level operator definition (not inside LET ... IN)
        op_m = _OP_DEF_RE.match(line)
        if op_m and len(op_m.group("indent")) == 0 and let_depth == 0:
            name = op_m.group("name")
            if name not in TLA_KEYWORDS:
                flush_decl()
                flush_op(line_no - 1)
                raw_params = op_m.group("params") or op_m.group("fparams") or ""
                params = [p.strip() for p in raw_params.split(",") if p.strip()]
                active_op = OperatorDef(
                    name=name,
                    params=params,
                    line=line_no,
                    end_line=line_no,
                    is_local=bool(op_m.group("local")),
                    body="",
                )
                rest = op_m.group("rest")
                active_op_lines = [rest] if rest.strip() else []
                # Update LET/IN depth on this first line
                masked_rest = mask_strings(rest)
                let_depth += len(re.findall(r"\bLET\b", masked_rest))
                let_depth = max(0, let_depth - len(re.findall(r"\bIN\b", masked_rest)))
                continue

        # Continuation lines
        if active_decl is not None:
            if sline:
                active_decl_buf.append(sline)
        elif active_op is not None:
            active_op_lines.append(line)
            masked_line = mask_strings(line)
            let_depth += len(re.findall(r"\bLET\b", masked_line))
            let_depth = max(0, let_depth - len(re.findall(r"\bIN\b", masked_line)))

    flush_decl()
    flush_op(end_idx)

    # Identify variable tuple aliases (e.g., vars == <<x, y, z>>)
    var_set = set(variables)
    aliases: dict[str, list[str]] = {}
    for op in operators:
        if not op.params:
            tup = _extract_tuple_alias(op.body, var_set)
            if tup is not None:
                aliases[op.name] = tup

    # Annotate operators (primed vars, unchanged vars, temporal ops, kind)
    for op in operators:
        op.primed_vars = _extract_primed_vars(op.body)
        op.unchanged_vars = _extract_unchanged_vars(op.body, aliases)
        op.temporal_ops = _find_temporal_ops(op.body)

        lower_name = op.name.lower()
        if op.name == "Init":
            op.kind = "init"
        elif op.name == "Next":
            op.kind = "next"
        elif op.name == "Spec" or (
            op.temporal_ops and ("[]" in op.temporal_ops) and ("Init" in op.body or "Next" in op.body)
        ):
            op.kind = "spec"
        elif op.name in TYPE_INV_NAMES:
            op.kind = "type_invariant"
        elif op.temporal_ops:
            op.kind = "temporal"
        elif op.name in aliases:
            op.kind = "var_tuple"
        elif op.primed_vars or op.unchanged_vars:
            op.kind = "action"
        elif not op.params and any(hint in lower_name for hint in INVARIANT_NAME_HINTS):
            op.kind = "invariant"
        elif not op.params and (
            re.search(r"\\A\b|/\s*\\|=>|=|<=|>=|<|>|\\in\b", mask_strings(op.body))
        ):
            # Could be a state predicate/invariant or a constant expression
            if any(re.search(rf"\b{re.escape(v)}\b", mask_strings(op.body)) for v in variables):
                op.kind = "invariant"
            else:
                op.kind = "helper"
        else:
            op.kind = "helper"

    # Build operator lookup
    op_by_name = {op.name: op for op in operators}
    action_ops = [op for op in operators if op.kind == "action"]
    action_names = {op.name for op in action_ops}
    helper_names = {op.name for op in operators if op.kind in ("helper", "invariant", "type_invariant")}

    # Propagate primed/unchanged vars for composite actions that delegate to sub-actions
    def effective_touched_vars(op: OperatorDef, visited: set[str] | None = None) -> tuple[set[str], set[str]]:
        if visited is None:
            visited = set()
        if op.name in visited:
            return set(op.primed_vars), set(op.unchanged_vars)
        visited.add(op.name)
        primed = set(op.primed_vars)
        unchanged = set(op.unchanged_vars)
        masked = mask_strings(op.body)
        for cand_name in action_names:
            if cand_name != op.name and re.search(rf"\b{re.escape(cand_name)}\b", masked):
                sub_p, sub_u = effective_touched_vars(op_by_name[cand_name], visited)
                primed |= sub_p
                unchanged |= sub_u
        return primed, unchanged

    # Special operators
    special_operators = {
        "init": next((op.name for op in operators if op.kind == "init"), None),
        "next": next((op.name for op in operators if op.kind == "next"), None),
        "spec": next((op.name for op in operators if op.kind == "spec"), None),
        "type_ok": next((op.name for op in operators if op.kind == "type_invariant"), None),
    }

    # Temporal formulas summary
    temporal_formulas: list[dict[str, Any]] = []
    for op in operators:
        if op.temporal_ops:
            temporal_formulas.append({
                "name": op.name,
                "line": op.line,
                "kind": op.kind,
                "operators": op.temporal_ops,
                "has_fairness": ("WF_" in op.temporal_ops or "SF_" in op.temporal_ops),
                "has_liveness": ("<>" in op.temporal_ops or "~>" in op.temporal_ops),
            })

    # -----------------------------------------------------------------------
    # Static Pitfall Linter
    # -----------------------------------------------------------------------
    lints: list[LintFinding] = []

    if module_name is None or footer_line is None:
        lints.append(LintFinding(
            severity="error",
            code="MISSING_MODULE_HEADER",
            line=1,
            operator=None,
            message="Missing valid TLA+ module header (`---- MODULE Name ----`) or footer (`====`).",
            fix="Wrap the module between `---- MODULE MySpec ----` and `====`.",
        ))

    if special_operators["init"] is None or special_operators["next"] is None:
        missing = [k.capitalize() for k in ("init", "next") if special_operators[k] is None]
        lints.append(LintFinding(
            severity="error",
            code="MISSING_INIT_OR_NEXT",
            line=header_line or 1,
            operator=None,
            message=f"Required state-machine operator(s) missing: {', '.join(missing)}.",
            fix="Define `Init == ...` (initial predicate) and `Next == ...` (next-state relation).",
        ))

    if variables and special_operators["type_ok"] is None:
        lints.append(LintFinding(
            severity="warning",
            code="MISSING_TYPE_OK",
            line=header_line or 1,
            operator=None,
            message="No `TypeOK` (or `TypeInv`) type-invariant operator defined.",
            fix="Add `TypeOK == /\\ var1 \\in Domain1 /\\ ...` and list `INVARIANT TypeOK` in your .cfg.",
        ))

    # Track which variables are primed anywhere
    all_primed: set[str] = set()

    for op in operators:
        all_primed.update(op.primed_vars)

        # Undeclared primed variables
        for pv in op.primed_vars:
            if pv not in var_set and pv not in op_by_name:
                lints.append(LintFinding(
                    severity="error",
                    code="UNDECLARED_PRIMED_VAR",
                    line=op.line,
                    operator=op.name,
                    message=f"Operator `{op.name}` primes `{pv}'`, which is not declared in VARIABLES.",
                    fix=f"Add `{pv}` to `VARIABLES` or fix the typo in `{op.name}`.",
                ))

        # Primed variables inside Init
        if op.kind == "init" and op.primed_vars:
            lints.append(LintFinding(
                severity="error",
                code="PRIMED_IN_INIT",
                line=op.line,
                operator=op.name,
                message=f"`Init` contains primed variable(s): {', '.join(op.primed_vars)}. Init must be a state predicate.",
                fix="Remove primes (`'`) in `Init` so it constrains the initial state only.",
            ))

        # Primed variables inside invariants
        if op.kind in ("type_invariant", "invariant") and op.primed_vars:
            lints.append(LintFinding(
                severity="error",
                code="PRIMED_IN_INVARIANT",
                line=op.line,
                operator=op.name,
                message=f"Invariant `{op.name}` contains primed variable(s): {', '.join(op.primed_vars)}.",
                fix="Remove primes for a state INVARIANT, or declare it under PROPERTY as an action formula.",
            ))

        # Action-specific checks
        if op.kind == "action" and op.primed_vars:
            eff_primed, eff_unchanged = effective_touched_vars(op)
            covered = eff_primed | eff_unchanged
            missing_vars = [v for v in variables if v not in covered]
            if missing_vars:
                missing_fmt = (
                    missing_vars[0]
                    if len(missing_vars) == 1
                    else "<<" + ", ".join(missing_vars) + ">>"
                )
                lints.append(LintFinding(
                    severity="error",
                    code="MISSING_UNCHANGED",
                    line=op.line,
                    operator=op.name,
                    message=(
                        f"Action `{op.name}` modifies {', '.join(op.primed_vars)} but leaves "
                        f"variable(s) {', '.join(missing_vars)} unconstrained (missing UNCHANGED)."
                    ),
                    fix=f"Add `/\\ UNCHANGED {missing_fmt}` to `{op.name}` (or explicitly assign primed values).",
                ))

            if not _has_enabling_guard(op.body, var_set, set(constants), helper_names):
                lints.append(LintFinding(
                    severity="warning",
                    code="UNGUARDED_PRIMED_VAR",
                    line=op.line,
                    operator=op.name,
                    message=(
                        f"Action `{op.name}` updates primed variable(s) ({', '.join(op.primed_vars)}) "
                        f"without an apparent unprimed enabling guard."
                    ),
                    fix=f"Add a state precondition (e.g. `/\\ state = \"ready\"` or bound check) before primed updates in `{op.name}`.",
                ))

            dup_primes = _detect_duplicate_prime_assignments(op.body)
            if dup_primes:
                lints.append(LintFinding(
                    severity="warning",
                    code="DUPLICATE_PRIME_ASSIGNMENT",
                    line=op.line,
                    operator=op.name,
                    message=f"Action `{op.name}` assigns `{', '.join(v + chr(39) for v in dup_primes)}` multiple times in one conjunction.",
                    fix="Ensure each primed variable is assigned once per action branch; conflicting equalities silently disable the action.",
                ))

        # Spec checks
        if op.kind == "spec":
            masked_spec = mask_strings(op.body)
            if re.search(r"\[\]\s*Next\b", masked_spec) and not re.search(r"\[\]\s*\[[^\]]+\]_", masked_spec):
                lints.append(LintFinding(
                    severity="warning",
                    code="SPEC_MISSING_STUTTERING",
                    line=op.line,
                    operator=op.name,
                    message=f"`{op.name}` uses `[]Next` instead of stuttering-invariant `[][Next]_vars`.",
                    fix="Write `Spec == Init /\\ [][Next]_vars` (where `vars == <<...>>`).",
                ))

    # Unused variables check (never primed anywhere)
    if variables and operators:
        for v in variables:
            if v not in all_primed:
                lints.append(LintFinding(
                    severity="warning",
                    code="UNUSED_VARIABLE",
                    line=header_line or 1,
                    operator=None,
                    message=f"Declared variable `{v}` is never primed in any action.",
                    fix=f"Either update `{v}'` in an action or replace `{v}` with a CONSTANT if it never changes.",
                ))

    # Missing fairness on liveness properties
    liveness_formulas = [tf for tf in temporal_formulas if tf["has_liveness"]]
    any_fairness = any(tf["has_fairness"] for tf in temporal_formulas)
    if liveness_formulas and not any_fairness:
        names = ", ".join(tf["name"] for tf in liveness_formulas)
        spec_op = op_by_name.get(special_operators["spec"] or "")
        lints.append(LintFinding(
            severity="warning",
            code="MISSING_FAIRNESS_ON_LIVENESS",
            line=spec_op.line if spec_op else liveness_formulas[0]["line"],
            operator=spec_op.name if spec_op else liveness_formulas[0]["name"],
            message=(
                f"Liveness property ({names}) defined without any `WF_` or `SF_` fairness condition. "
                "TLC will trivially falsify liveness via infinite stuttering."
            ),
            fix="Add weak or strong fairness to `Spec`, e.g. `Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)`.",
        ))

    error_count = sum(1 for item in lints if item.severity == "error")
    warning_count = sum(1 for item in lints if item.severity == "warning")
    info_count = sum(1 for item in lints if item.severity == "info")

    if error_count > 0:
        status = "errors"
    elif warning_count > 0:
        status = "warnings"
    else:
        status = "ok"

    return {
        "file": str(file_path),
        "module": module_name,
        "extends": extends,
        "constants": constants,
        "variables": variables,
        "var_tuples": aliases,
        "special_operators": special_operators,
        "actions": [op.name for op in action_ops],
        "invariants": [
            op.name for op in operators if op.kind in ("type_invariant", "invariant")
        ],
        "temporal_formulas": temporal_formulas,
        "operators": [
            {
                "name": op.name,
                "params": op.params,
                "line": op.line,
                "end_line": op.end_line,
                "kind": op.kind,
                "primed_vars": op.primed_vars,
                "unchanged_vars": op.unchanged_vars,
                "temporal_ops": op.temporal_ops,
            }
            for op in operators
        ],
        "lints": [asdict(item) for item in lints],
        "summary": {
            "status": status,
            "operator_count": len(operators),
            "action_count": len(action_ops),
            "invariant_count": sum(1 for op in operators if op.kind in ("type_invariant", "invariant")),
            "temporal_count": len(temporal_formulas),
            "errors": error_count,
            "warnings": warning_count,
            "info": info_count,
        },
    }


def format_parse_human(result: dict[str, Any]) -> str:
    lines: list[str] = []
    mod = result["module"] or "<unnamed>"
    s = result["summary"]
    lines.append(f"=== TLA+ Parse & Lint Report: MODULE {mod} ===")
    lines.append(f"File:       {result['file']}")
    lines.append(f"EXTENDS:    {', '.join(result['extends']) or '(none)'}")
    lines.append(f"CONSTANTS:  {', '.join(result['constants']) or '(none)'}")
    lines.append(f"VARIABLES:  {', '.join(result['variables']) or '(none)'}")
    spec_ops = result["special_operators"]
    lines.append(
        f"Core Ops:   Init={spec_ops['init'] or '-'}  Next={spec_ops['next'] or '-'}  "
        f"Spec={spec_ops['spec'] or '-'}  TypeOK={spec_ops['type_ok'] or '-'}"
    )
    lines.append(f"Actions:    {', '.join(result['actions']) or '(none)'}")
    lines.append(f"Invariants: {', '.join(result['invariants']) or '(none)'}")
    if result["temporal_formulas"]:
        t_desc = ", ".join(
            f"{t['name']}({','.join(t['operators'])})" for t in result["temporal_formulas"]
        )
        lines.append(f"Temporal:   {t_desc}")
    lines.append("")
    lines.append(
        f"Lint Status: {s['status'].upper()} "
        f"({s['errors']} error(s), {s['warnings']} warning(s), {s['info']} info)"
    )
    if not result["lints"]:
        lines.append("  [OK] Zero static pitfalls detected.")
    else:
        for f in result["lints"]:
            sev = f["severity"].upper()
            loc = f"L{f['line']}" + (f" [{f['operator']}]" if f["operator"] else "")
            lines.append(f"  [{sev}] {f['code']} ({loc}): {f['message']}")
            lines.append(f"         Fix: {f['fix']}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Subcommand 2: explain-tlc (TLC Log Parser + State Diff + Root-Cause Engine)
# ---------------------------------------------------------------------------

_STATE_HEADER_RE = re.compile(
    r"^State\s+(?P<num>\d+):\s*(?:<(?P<action>[^>]+)>|(?P<raw>.+))$"
)
_BACK_TO_STATE_RE = re.compile(
    r"^Back to state\s+(?P<num>\d+)(?::\s*<(?P<action>[^>]+)>)?\s*$"
)
_ACTION_LOC_RE = re.compile(
    r"^(?P<name>.+?)\s+line\s+(?P<line>\d+),\s*col\s+(?P<col>\d+)\s+to\s+line\s+\d+,\s*col\s+\d+\s+of\s+module\s+(?P<mod>[A-Za-z_][A-Za-z0-9_]*)$"
)
_VAR_ASSIGN_RE = re.compile(r"^(?:/\\\s*)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.*)$")


def _parse_action_meta(raw_action: str) -> dict[str, Any]:
    raw_action = raw_action.strip()
    m = _ACTION_LOC_RE.match(raw_action)
    if m:
        return {
            "action": m.group("name").strip(),
            "module": m.group("mod"),
            "line": int(m.group("line")),
            "col": int(m.group("col")),
            "raw": raw_action,
        }
    return {
        "action": raw_action,
        "module": None,
        "line": None,
        "col": None,
        "raw": raw_action,
    }


def _normalize_val(val: str) -> str:
    """Compact internal multi-line indentation while keeping TLA+ value readable."""
    lines = [ln.strip() for ln in val.strip().splitlines() if ln.strip()]
    return " ".join(lines)


def explain_tlc_log(log_text: str, source_label: str = "<stdin>") -> dict[str, Any]:
    """Parse TLC model checker output, compute state diffs, and diagnose root cause."""
    lines = log_text.splitlines()

    # 1. Extract metadata & metrics
    tlc_version: str | None = None
    metrics: dict[str, Any] = {}
    error_lines: list[str] = []
    nested_locations: list[str] = []

    for line in lines:
        s = line.strip()
        if s.startswith("TLC2 Version"):
            tlc_version = s
        m_states = re.search(
            r"(\d[\d,]*)\s+states generated,\s+(\d[\d,]*)\s+distinct states found,\s+(\d[\d,]*)\s+states left on queue",
            s,
        )
        if m_states:
            metrics["states_generated"] = int(m_states.group(1).replace(",", ""))
            metrics["distinct_states"] = int(m_states.group(2).replace(",", ""))
            metrics["states_left_on_queue"] = int(m_states.group(3).replace(",", ""))
        m_depth = re.search(r"The depth of the complete state graph search is\s+(\d+)", s)
        if m_depth:
            metrics["search_depth"] = int(m_depth.group(1))
        m_fin = re.search(r"Finished in\s+(.+?)\s+at\s+(.+)$", s)
        if m_fin:
            metrics["duration"] = m_fin.group(1).strip()
        if s.startswith("Error:"):
            error_lines.append(s)
        m_loc = re.match(r"^\d+\.\s+Line\s+\d+,\s*column\s+\d+.*in\s+[A-Za-z_][A-Za-z0-9_]*", s)
        if m_loc:
            nested_locations.append(s)

    # 2. Classify error type
    error_type = "UNKNOWN"
    violated_property: str | None = None
    error_headline: str | None = error_lines[0] if error_lines else None
    full_error_blob = "\n".join(error_lines)

    if "Model checking completed. No error has been found." in log_text:
        error_type = "SUCCESS"
        error_headline = "Model checking completed. No error has been found."
    elif m := re.search(r"Error:\s*Invariant\s+([A-Za-z_][A-Za-z0-9_]*)\s+is violated", full_error_blob):
        error_type = "INVARIANT_VIOLATION"
        violated_property = m.group(1)
        error_headline = m.group(0)
    elif re.search(r"Error:\s*Deadlock reached\.", full_error_blob):
        error_type = "DEADLOCK"
        error_headline = "Error: Deadlock reached."
    elif re.search(r"Error:\s*Temporal properties were violated\.", full_error_blob):
        error_type = "LIVENESS_VIOLATION"
        error_headline = "Error: Temporal properties were violated."
    elif m := re.search(r"Error:\s*Action property\s+([A-Za-z_][A-Za-z0-9_]*)\s+is violated", full_error_blob):
        error_type = "ACTION_PROPERTY_VIOLATION"
        violated_property = m.group(1)
        error_headline = m.group(0)
    elif "The first argument of Assert evaluated to FALSE" in log_text:
        error_type = "ASSERTION_FAILURE"
    elif (
        "Evaluating invariant" in full_error_blob
        or "Attempted to " in log_text
        or "nested expressions at the following positions" in log_text
    ):
        error_type = "EVALUATION_ERROR"
    elif "Semantic errors:" in log_text or "Parse Error" in log_text or "configuration file" in full_error_blob.lower():
        error_type = "CONFIG_OR_PARSE_ERROR"

    # 3. Parse counterexample trace states
    raw_states: list[dict[str, Any]] = []
    lasso_back_to: dict[str, Any] | None = None
    stuttering_state: int | None = None

    current_state: dict[str, Any] | None = None
    current_var: str | None = None
    current_val_lines: list[str] = []

    def flush_var() -> None:
        nonlocal current_var, current_val_lines
        if current_state is not None and current_var is not None:
            current_state["variables"][current_var] = _normalize_val("\n".join(current_val_lines))
        current_var = None
        current_val_lines = []

    def flush_state() -> None:
        nonlocal current_state
        flush_var()
        if current_state is not None:
            raw_states.append(current_state)
            current_state = None

    for line in lines:
        s = line.strip()

        # Check "Back to state N: <Action ...>"
        bm = _BACK_TO_STATE_RE.match(s)
        if bm:
            flush_state()
            meta = _parse_action_meta(bm.group("action")) if bm.group("action") else {
                "action": "CycleBackEdge", "module": None, "line": None, "col": None, "raw": s
            }
            lasso_back_to = {
                "target_state": int(bm.group("num")),
                **meta,
            }
            continue

        # Check "State N: <Action ...>" or "State N: Stuttering"
        sm = _STATE_HEADER_RE.match(s)
        if sm:
            flush_state()
            num = int(sm.group("num"))
            if sm.group("action"):
                meta = _parse_action_meta(sm.group("action"))
                current_state = {
                    "state_num": num,
                    **meta,
                    "is_stuttering": False,
                    "variables": {},
                }
            else:
                raw_label = (sm.group("raw") or "").strip()
                is_stut = raw_label.lower() == "stuttering"
                if is_stut:
                    stuttering_state = num
                current_state = {
                    "state_num": num,
                    "action": raw_label,
                    "module": None,
                    "line": None,
                    "col": None,
                    "raw": raw_label,
                    "is_stuttering": is_stut,
                    "variables": {},
                }
            continue

        if current_state is not None:
            # Stop collecting state variables when TLC prints summary lines after trace
            if (
                re.match(r"^\d[\d,]*\s+states generated", s)
                or s.startswith("Finished in ")
                or s.startswith("Error:")
                or s.startswith("The depth of ")
            ):
                flush_state()
                continue

            if not s:
                continue

            # New variable assignment line (either `/\ x = ...` or top-level `x = ...` at col 0)
            is_indented_continuation = line.startswith(("  ", "\t")) and not s.startswith("/\\")
            vm = _VAR_ASSIGN_RE.match(s)
            if vm and not is_indented_continuation and vm.group(1) not in TLA_KEYWORDS:
                flush_var()
                current_var = vm.group(1)
                current_val_lines = [vm.group(2)]
            elif current_var is not None:
                current_val_lines.append(s)

    flush_state()

    # 4. Compute exact state-by-state variable diffs
    trace_diffs: list[dict[str, Any]] = []
    prev_vars: dict[str, str] | None = None

    for st in raw_states:
        cur_vars: dict[str, str] = st["variables"]
        if st["is_stuttering"]:
            trace_diffs.append({
                "state_num": st["state_num"],
                "action": "Stuttering",
                "module": st["module"],
                "line": st["line"],
                "is_stuttering": True,
                "changed": {},
                "unchanged": sorted(prev_vars.keys()) if prev_vars else [],
                "variables": dict(prev_vars) if prev_vars else {},
            })
            continue

        if prev_vars is None:
            trace_diffs.append({
                "state_num": st["state_num"],
                "action": st["action"],
                "module": st["module"],
                "line": st["line"],
                "is_stuttering": False,
                "changed": {k: {"before": None, "after": v} for k, v in cur_vars.items()},
                "unchanged": [],
                "variables": cur_vars,
            })
        else:
            changed: dict[str, dict[str, str | None]] = {}
            unchanged: list[str] = []
            all_keys = list(dict.fromkeys(list(prev_vars.keys()) + list(cur_vars.keys())))
            for k in all_keys:
                old_v = prev_vars.get(k)
                new_v = cur_vars.get(k)
                if old_v != new_v:
                    changed[k] = {"before": old_v, "after": new_v}
                else:
                    unchanged.append(k)
            trace_diffs.append({
                "state_num": st["state_num"],
                "action": st["action"],
                "module": st["module"],
                "line": st["line"],
                "is_stuttering": False,
                "changed": changed,
                "unchanged": unchanged,
                "variables": cur_vars,
            })
        prev_vars = cur_vars

    # 5. Analyze lasso loop (for liveness counterexamples)
    lasso_loop: dict[str, Any] | None = None
    if lasso_back_to is not None and raw_states:
        start_num = lasso_back_to["target_state"]
        end_num = raw_states[-1]["state_num"]
        cycle_states = [s for s in raw_states if s["state_num"] >= start_num]
        cycle_actions = [s["action"] for s in cycle_states[1:]] + [lasso_back_to["action"]]
        lasso_loop = {
            "cycle_start_state": start_num,
            "cycle_end_state": end_num,
            "cycle_length": len(cycle_states),
            "cycle_actions": cycle_actions,
            "back_edge_action": lasso_back_to["action"],
            "is_stuttering_lasso": False,
        }
    elif stuttering_state is not None:
        lasso_loop = {
            "cycle_start_state": max(1, stuttering_state - 1),
            "cycle_end_state": stuttering_state,
            "cycle_length": 1,
            "cycle_actions": ["Stuttering"],
            "back_edge_action": "Stuttering",
            "is_stuttering_lasso": True,
        }

    # 6. Build root-cause diagnosis and concrete fix suggestions
    diagnosis = _build_tlc_diagnosis(
        error_type=error_type,
        violated_property=violated_property,
        trace_diffs=trace_diffs,
        lasso_loop=lasso_loop,
        nested_locations=nested_locations,
        error_lines=error_lines,
        metrics=metrics,
    )

    return {
        "source": source_label,
        "tlc_version": tlc_version,
        "error_type": error_type,
        "error_headline": error_headline,
        "violated_property": violated_property,
        "metrics": metrics,
        "trace_length": len(trace_diffs),
        "trace": trace_diffs,
        "lasso_loop": lasso_loop,
        "nested_locations": nested_locations,
        "diagnosis": diagnosis,
    }


def _build_tlc_diagnosis(
    *,
    error_type: str,
    violated_property: str | None,
    trace_diffs: list[dict[str, Any]],
    lasso_loop: dict[str, Any] | None,
    nested_locations: list[str],
    error_lines: list[str],
    metrics: dict[str, Any],
) -> dict[str, Any]:
    last_step = trace_diffs[-1] if trace_diffs else None
    last_action = last_step["action"] if last_step else None
    last_changed = list(last_step["changed"].keys()) if last_step else []

    if error_type == "SUCCESS":
        distinct = metrics.get("distinct_states", "unknown")
        return {
            "root_cause": f"Model checking succeeded across {distinct} distinct states with 0 violations.",
            "failing_step": None,
            "fix_suggestions": [
                "Increase CONSTANT bounds or model-value set sizes incrementally to widen coverage.",
                "Verify reachability of key target states by temporarily negating a goal invariant to confirm non-vacuous execution.",
            ],
        }

    if error_type == "INVARIANT_VIOLATION":
        prop = violated_property or "Invariant"
        if last_step and last_step["state_num"] == 1:
            root = f"Invariant `{prop}` is already violated in State 1 (initial state defined by `Init`)."
            fixes = [
                f"Inspect `Init` and ensure initial variable values satisfy `{prop}`.",
                f"If `{prop}` is `TypeOK`, verify every variable's initial domain matches its declared type set.",
            ]
        else:
            changed_desc = ", ".join(
                f"{k}: {v['before']} -> {v['after']}"
                for k, v in (last_step["changed"].items() if last_step else [])
            )
            loc_str = f" ({last_step['module']} L{last_step['line']})" if (last_step and last_step["line"]) else ""
            root = (
                f"Invariant `{prop}` broke at State {last_step['state_num'] if last_step else '?'} "
                f"via action `{last_action}`{loc_str}. "
                f"Triggering mutation: {changed_desc or 'no variable diff parsed'}."
            )
            fixes = [
                f"Strengthen the enabling guard in `{last_action}` so this transition cannot fire when `{prop}` would be invalidated.",
                f"Check whether `{last_action}` performs a non-atomic check-then-act across multiple states (interleaving bug) or omits an `UNCHANGED` clause.",
                f"Verify `{prop}` itself matches the intended specification and isn't overly strict on intermediate states.",
            ]
        return {
            "root_cause": root,
            "failing_step": {
                "state_num": last_step["state_num"] if last_step else None,
                "action": last_action,
                "changed_vars": last_changed,
            },
            "fix_suggestions": fixes,
        }

    if error_type == "DEADLOCK":
        frozen_vars = last_step["variables"] if last_step else {}
        root = (
            f"Deadlock reached at State {last_step['state_num'] if last_step else '?'} "
            f"after `{last_action}`: NO disjunct in `Next` is enabled from this state."
        )
        fixes = [
            f"Evaluate every action guard in `Next` against the State {last_step['state_num'] if last_step else '?'} variable snapshot ({', '.join(f'{k}={v}' for k, v in list(frozen_vars.items())[:4])}).",
            "If this terminal state is an intentional completion state, add a stuttering/terminating action `Terminating == done /\\ UNCHANGED vars` to `Next` (or pass `-deadlock` to TLC).",
            "If unintentional, inspect circular waits (lock acquisition order), exhausted queues/tokens without refill, or overly tight guards blocking recovery.",
        ]
        return {
            "root_cause": root,
            "failing_step": {
                "state_num": last_step["state_num"] if last_step else None,
                "action": last_action,
                "changed_vars": last_changed,
            },
            "fix_suggestions": fixes,
        }

    if error_type == "LIVENESS_VIOLATION":
        if lasso_loop and lasso_loop["is_stuttering_lasso"]:
            root = (
                f"Temporal/liveness property violated via infinite STUTTERING starting at State "
                f"{lasso_loop['cycle_start_state']}: the system stops taking steps forever."
            )
            fixes = [
                "Add weak fairness `WF_vars(Next)` (or `WF_vars(ProgressAction)`) to `Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)`.",
                "Ensure the progress action is continuously enabled in the stuttering state; if it is only repeatedly enabled, use strong fairness `SF_vars(Action)`.",
            ]
        elif lasso_loop:
            cycle_str = " -> ".join(lasso_loop["cycle_actions"])
            root = (
                f"Temporal/liveness property violated by an infinite LASSO CYCLE "
                f"(State {lasso_loop['cycle_start_state']} .. State {lasso_loop['cycle_end_state']} -> "
                f"Back to state {lasso_loop['cycle_start_state']}): [{cycle_str}]."
            )
            fixes = [
                f"Check if the cycle `{cycle_str}` starves a waiting process/request (livelock or unfair scheduling).",
                "If the starved action is only *intermittently* enabled around the cycle, upgrade `WF_vars(Action)` to strong fairness `SF_vars(Action)`.",
                "If this cycle represents a genuine protocol livelock (e.g., symmetric retry collision or split-vote loop), add tie-breaking, backoff, turn-taking, or epoch progression.",
            ]
        else:
            root = "Temporal/liveness property violated; TLC produced an infinite counterexample behavior."
            fixes = [
                "Check `Spec` for missing `WF_vars(...)` or `SF_vars(...)` fairness constraints.",
                "Inspect the tail of the trace to determine whether the violation is stuttering or an unfair action cycle.",
            ]
        return {
            "root_cause": root,
            "failing_step": {
                "state_num": last_step["state_num"] if last_step else None,
                "action": last_action,
                "lasso_loop": lasso_loop,
            },
            "fix_suggestions": fixes,
        }

    if error_type == "ACTION_PROPERTY_VIOLATION":
        prop = violated_property or "ActionProperty"
        root = (
            f"Action property `{prop}` failed on transition to State "
            f"{last_step['state_num'] if last_step else '?'} (`{last_action}`)."
        )
        return {
            "root_cause": root,
            "failing_step": {
                "state_num": last_step["state_num"] if last_step else None,
                "action": last_action,
                "changed_vars": last_changed,
            },
            "fix_suggestions": [
                f"Compare State {(last_step['state_num'] - 1) if last_step else '?'} vs State {last_step['state_num'] if last_step else '?'} diffs against `{prop}`.",
                f"Ensure `{last_action}` preserves monotonicity / step constraints required by `{prop}`.",
            ],
        }

    if error_type == "EVALUATION_ERROR":
        loc_hint = nested_locations[0] if nested_locations else (error_lines[0] if error_lines else "unknown location")
        return {
            "root_cause": f"TLC runtime evaluation error during model checking: {loc_hint}",
            "failing_step": {"locations": nested_locations},
            "fix_suggestions": [
                "Check for function application outside `DOMAIN f` (e.g. `f[k]` where `k \\notin DOMAIN f`) or `Head(<<>>)` / `Tail(<<>>)` on an empty sequence.",
                "Ensure heterogeneous types (e.g. string vs integer or NULL) are not compared with `<` / `>` or mixed in a single set.",
                "Add `INVARIANT TypeOK` as the FIRST invariant in `.cfg` so type violations are caught before downstream operators fail.",
            ],
        }

    if error_type == "CONFIG_OR_PARSE_ERROR":
        return {
            "root_cause": f"SANY/TLC failed before state exploration: {error_lines[0] if error_lines else 'parse/config error'}.",
            "failing_step": None,
            "fix_suggestions": [
                "Verify every `CONSTANT` declared in the `.tla` module has a valid assignment in the `.cfg` file.",
                "Ensure every `INVARIANT` and `PROPERTY` named in `.cfg` exists with zero parameters in the `.tla` module.",
            ],
        }

    return {
        "root_cause": error_lines[0] if error_lines else "Unrecognized TLC output format.",
        "failing_step": None,
        "fix_suggestions": [
            "Pass full TLC stdout/stderr (including `Error:` and `State 1:` lines) to `explain-tlc`.",
        ],
    }


def format_explain_human(result: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append(f"=== TLC Counterexample Diagnosis ({result['error_type']}) ===")
    if result["error_headline"]:
        lines.append(f"Headline:   {result['error_headline']}")
    if result["violated_property"]:
        lines.append(f"Property:   {result['violated_property']}")
    if result["metrics"]:
        m = result["metrics"]
        parts = []
        if "states_generated" in m:
            parts.append(f"{m['states_generated']} generated")
        if "distinct_states" in m:
            parts.append(f"{m['distinct_states']} distinct")
        if "duration" in m:
            parts.append(f"in {m['duration']}")
        if parts:
            lines.append(f"Search:     {', '.join(parts)}")
    lines.append("")
    lines.append(f"Root Cause: {result['diagnosis']['root_cause']}")
    lines.append("")

    if result["trace"]:
        lines.append(f"State-by-State Trace Diff ({result['trace_length']} states):")
        for step in result["trace"]:
            loc = f" [{step['module']}:L{step['line']}]" if step.get("line") else ""
            lines.append(f"  State {step['state_num']}: <{step['action']}>{loc}")
            if step["is_stuttering"]:
                lines.append("    (stuttering — all variables unchanged)")
            elif step["state_num"] == 1:
                for var, diff in step["changed"].items():
                    lines.append(f"    init  {var} = {diff['after']}")
            else:
                if step["changed"]:
                    for var, diff in step["changed"].items():
                        lines.append(f"    DIFF  {var}: {diff['before']}  -->  {diff['after']}")
                else:
                    lines.append("    (no variable values changed)")
                if step["unchanged"]:
                    lines.append(f"    same  ({', '.join(step['unchanged'])})")

    if result["lasso_loop"]:
        ll = result["lasso_loop"]
        lines.append("")
        kind = "Stuttering Loop" if ll["is_stuttering_lasso"] else "Infinite Cycle"
        lines.append(
            f"Lasso Loop ({kind}): State {ll['cycle_start_state']} -> ... -> "
            f"State {ll['cycle_end_state']} -> Back to state {ll['cycle_start_state']}"
        )
        lines.append(f"  Cycle Actions: {' -> '.join(ll['cycle_actions'])}")

    lines.append("")
    lines.append("Recommended Fixes:")
    for idx, fix in enumerate(result["diagnosis"]["fix_suggestions"], start=1):
        lines.append(f"  {idx}. {fix}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Subcommand 3: gen-cfg (TLC .cfg Generator + Invariant/Property Templates)
# ---------------------------------------------------------------------------

def _guess_constant_value(name: str) -> tuple[str, bool]:
    """Return (suggested_cfg_value, is_symmetry_set_candidate)."""
    low = name.lower()
    if low in ("null", "nil", "none", "empty", "nobody", "noleader"):
        return name, False
    if low == "rm" or any(k in low for k in ("procs", "processes", "nodes", "servers", "clients", "workers", "rms", "keys", "threads", "actors", "pids")):
        prefix = "r" if low == "rm" else (re.sub(r"s$", "", low)[:1] or "p")
        return f"{{{prefix}1, {prefix}2, {prefix}3}}", True
    if any(k in low for k in ("items", "values", "msgs", "requests", "tasks", "resources")):
        prefix = re.sub(r"s$", "", low)[:1] or "v"
        return f"{{{prefix}1, {prefix}2}}", False
    if any(k in low for k in ("max", "cap", "capacity", "limit", "bound", "size", "depth", "rate", "burst", "tokens", "retries", "terms", "epochs")):
        return "3", False
    if re.fullmatch(r"[nmk]", low):
        return "3", False
    return f"TODO_{name}", False


def generate_cfg_and_templates(parsed: dict[str, Any], use_init_next: bool = False) -> dict[str, Any]:
    """Generate a ready-to-run TLC .cfg file and invariant/property templates."""
    mod = parsed["module"] or "Spec"
    spec_ops = parsed["special_operators"]
    constants = parsed["constants"]
    variables = parsed["variables"]
    invariants = list(parsed["invariants"])
    temporals = [
        t["name"] for t in parsed["temporal_formulas"]
        if t["name"] != spec_ops.get("spec")
    ]

    # Put TypeOK first among invariants
    type_ok = spec_ops.get("type_ok")
    if type_ok and type_ok in invariants:
        invariants.remove(type_ok)
        invariants.insert(0, type_ok)

    cfg_lines: list[str] = [
        f"\\* TLC Model Checker Configuration for MODULE {mod}",
        f"\\* Generated by tla_helper.py v{VERSION}",
        "",
    ]

    if spec_ops.get("spec") and not use_init_next:
        cfg_lines.append(f"SPECIFICATION {spec_ops['spec']}")
    else:
        cfg_lines.append(f"INIT {spec_ops.get('init') or 'Init'}")
        cfg_lines.append(f"NEXT {spec_ops.get('next') or 'Next'}")

    sym_candidates: list[str] = []
    if constants:
        cfg_lines.append("")
        cfg_lines.append("CONSTANTS")
        for c in constants:
            val, is_sym = _guess_constant_value(c)
            if is_sym:
                sym_candidates.append(c)
            cfg_lines.append(f"    {c} = {val}")

    if invariants:
        cfg_lines.append("")
        cfg_lines.append("INVARIANTS")
        for inv in invariants:
            cfg_lines.append(f"    {inv}")
    else:
        cfg_lines.append("")
        cfg_lines.append("\\* INVARIANTS")
        cfg_lines.append("\\*     TypeOK")

    if temporals:
        cfg_lines.append("")
        cfg_lines.append("PROPERTIES")
        for prop in temporals:
            cfg_lines.append(f"    {prop}")
    else:
        cfg_lines.append("")
        cfg_lines.append("\\* PROPERTIES")
        cfg_lines.append("\\*     LivenessProp")

    if sym_candidates:
        cfg_lines.append("")
        cfg_lines.append(f"\\* Optional state-space reduction (requires `EXTENDS TLC` and `Symmetry == Permutations({sym_candidates[0]})`):")
        cfg_lines.append("\\* SYMMETRY Symmetry")

    cfg_lines.append("")
    cfg_lines.append("\\* Optional deadlock check override (only for intentionally terminating specs):")
    cfg_lines.append("\\* CHECK_DEADLOCK FALSE")

    cfg_content = "\n".join(cfg_lines) + "\n"

    # Build TLA+ invariant & property test-case templates
    vars_tuple = "<<" + ", ".join(variables) + ">>" if variables else "<<>>"
    typeok_body = (
        "\n".join(f"    /\\ {v} \\in DOMAIN_{v.upper()}" for v in variables)
        if variables
        else "    TRUE"
    )
    templates = {
        "type_invariant": f"TypeOK ==\n{typeok_body}",
        "safety_invariant": (
            f"SafetyInvariant ==\n"
            f"    \\* Assert a state predicate that MUST hold in every reachable state.\n"
            f"    \\* Example: ~BadCondition({', '.join(variables[:2]) or 'state'})\n"
            f"    TRUE"
        ),
        "liveness_property": (
            f"LivenessProperty ==\n"
            f"    \\* Assert eventual progress (requires WF_{spec_ops.get('spec') and 'vars' or 'vars'}(...) in Spec).\n"
            f"    \\* Example: RequestPending ~> RequestCompleted\n"
            f"    <>(TRUE)"
        ),
        "fair_spec_template": (
            f"vars == {vars_tuple}\n"
            f"FairSpec == {spec_ops.get('init') or 'Init'} /\\ [][{spec_ops.get('next') or 'Next'}]_vars /\\ WF_vars({spec_ops.get('next') or 'Next'})"
        ),
        "reachability_test": (
            f"\\* Reachability Sanity Check (should FAIL with a counterexample showing the target state is reachable!):\n"
            f"NotGoalReached == ~(TRUE \\* replace with your target completion predicate\n)"
        ),
    }

    tlc_cmd = f"java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC -workers auto -config {mod}.cfg {mod}.tla"

    notes: list[str] = []
    if not type_ok:
        notes.append("No TypeOK invariant detected; add TypeOK from `templates.type_invariant` and enable it under INVARIANTS.")
    if temporals and not any(t["has_fairness"] for t in parsed["temporal_formulas"]):
        notes.append("Temporal properties detected without WF_/SF_ fairness in Spec; TLC will flag stuttering violations unless fairness is added.")
    if sym_candidates:
        notes.append(f"Symmetry reduction candidate set(s): {', '.join(sym_candidates)} (speeds up TLC dramatically).")

    return {
        "module": mod,
        "cfg_filename": f"{mod}.cfg",
        "cfg_content": cfg_content,
        "invariants": invariants,
        "properties": temporals,
        "constants": constants,
        "symmetry_candidates": sym_candidates,
        "templates": templates,
        "tlc_command": tlc_cmd,
        "notes": notes,
    }


def format_gencfg_human(result: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append(f"=== Generated TLC Configuration: {result['cfg_filename']} ===")
    lines.append(result["cfg_content"].rstrip())
    lines.append("")
    lines.append("=== Run Command ===")
    lines.append(f"  {result['tlc_command']}")
    lines.append("")
    lines.append("=== Invariant & Property Test Templates ===")
    for key, snippet in result["templates"].items():
        lines.append(f"-- {key} --")
        lines.append(snippet)
        lines.append("")
    if result["notes"]:
        lines.append("=== Notes ===")
        for note in result["notes"]:
            lines.append(f"  - {note}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Subcommand 4: translate (Idiomatic Distributed-Systems TLA+ Patterns)
# ---------------------------------------------------------------------------

def _pattern_mutex(mod: str) -> dict[str, Any]:
    tla = f"""---- MODULE {mod} ----
EXTENDS Naturals

CONSTANTS Procs, MaxTicket

VARIABLES pc, ticket, serving

vars == <<pc, ticket, serving>>

TypeOK ==
    /\\ pc \\in [Procs -> {{"idle", "waiting", "crit"}}]
    /\\ ticket \\in [Procs -> 0..MaxTicket]
    /\\ serving \\in 0..MaxTicket

Init ==
    /\\ pc = [p \\in Procs |-> "idle"]
    /\\ ticket = [p \\in Procs |-> 0]
    /\\ serving = 0

MaxVal(f) ==
    CHOOSE m \\in 0..MaxTicket :
        (/\\ \\A p \\in Procs : f[p] <= m
         /\\ \\E p \\in Procs : f[p] = m)

Request(p) ==
    /\\ pc[p] = "idle"
    /\\ LET nextTicket == MaxVal(ticket) + 1
       IN  /\\ nextTicket <= MaxTicket
           /\\ ticket' = [ticket EXCEPT ![p] = nextTicket]
           /\\ pc' = [pc EXCEPT ![p] = "waiting"]
           /\\ serving' = IF serving = 0 THEN nextTicket ELSE serving

Enter(p) ==
    /\\ pc[p] = "waiting"
    /\\ ticket[p] = serving
    /\\ pc' = [pc EXCEPT ![p] = "crit"]
    /\\ UNCHANGED <<ticket, serving>>

Exit(p) ==
    /\\ pc[p] = "crit"
    /\\ pc' = [pc EXCEPT ![p] = "idle"]
    /\\ ticket' = [ticket EXCEPT ![p] = 0]
    /\\ serving' = IF \\E q \\in Procs : q # p /\\ pc[q] = "waiting"
                   THEN serving + 1
                   ELSE 0

ResetTickets ==
    /\\ \\A p \\in Procs : pc[p] = "idle"
    /\\ serving = 0
    /\\ UNCHANGED vars

Next ==
    \\/ \\E p \\in Procs : Request(p) \\/ Enter(p) \\/ Exit(p)
    \\/ ResetTickets

Spec ==
    Init /\\ [][Next]_vars /\\ \\A p \\in Procs : WF_vars(Enter(p)) /\\ WF_vars(Exit(p))

MutualExclusion ==
    \\A p, q \\in Procs : (pc[p] = "crit" /\\ pc[q] = "crit") => p = q

EventualEntry ==
    \\A p \\in Procs : (pc[p] = "waiting") ~> (pc[p] = "crit")
====
"""
    cfg = """SPECIFICATION Spec

CONSTANTS
    Procs = {p1, p2, p3}
    MaxTicket = 4

INVARIANTS
    TypeOK
    MutualExclusion

PROPERTIES
    EventualEntry
"""
    return {
        "pattern": "mutex",
        "module": mod,
        "summary": "FIFO ticket-based mutual exclusion for N concurrent processes with safety and starvation-freedom liveness.",
        "variables": ["pc", "ticket", "serving"],
        "invariants": ["TypeOK", "MutualExclusion"],
        "properties": ["EventualEntry"],
        "tla": tla,
        "cfg": cfg,
    }


def _pattern_lock(mod: str) -> dict[str, Any]:
    tla = f"""---- MODULE {mod} ----
EXTENDS Naturals

CONSTANTS Clients, MaxEpoch, NULL

VARIABLES holder, epoch, clientToken, storageEpoch, rejectedStale

vars == <<holder, epoch, clientToken, storageEpoch, rejectedStale>>

TypeOK ==
    /\\ holder \\in Clients \\cup {{NULL}}
    /\\ epoch \\in 0..MaxEpoch
    /\\ clientToken \\in [Clients -> 0..MaxEpoch]
    /\\ storageEpoch \\in 0..MaxEpoch
    /\\ rejectedStale \\in 0..MaxEpoch

Init ==
    /\\ holder = NULL
    /\\ epoch = 0
    /\\ clientToken = [c \\in Clients |-> 0]
    /\\ storageEpoch = 0
    /\\ rejectedStale = 0

Acquire(c) ==
    /\\ holder = NULL
    /\\ epoch < MaxEpoch
    /\\ holder' = c
    /\\ epoch' = epoch + 1
    /\\ clientToken' = [clientToken EXCEPT ![c] = epoch + 1]
    /\\ UNCHANGED <<storageEpoch, rejectedStale>>

LeaseExpire ==
    /\\ holder # NULL
    /\\ holder' = NULL
    /\\ UNCHANGED <<epoch, clientToken, storageEpoch, rejectedStale>>

Release(c) ==
    /\\ holder = c
    /\\ holder' = NULL
    /\\ clientToken' = [clientToken EXCEPT ![c] = 0]
    /\\ UNCHANGED <<epoch, storageEpoch, rejectedStale>>

FencedWrite(c) ==
    /\\ clientToken[c] > 0
    /\\ IF clientToken[c] >= storageEpoch
       THEN /\\ storageEpoch' = clientToken[c]
            /\\ UNCHANGED rejectedStale
       ELSE /\\ rejectedStale < MaxEpoch
            /\\ rejectedStale' = rejectedStale + 1
            /\\ UNCHANGED storageEpoch
    /\\ UNCHANGED <<holder, epoch, clientToken>>

Next ==
    \\/ LeaseExpire
    \\/ \\E c \\in Clients : Acquire(c) \\/ Release(c) \\/ FencedWrite(c)

Spec ==
    Init /\\ [][Next]_vars /\\ WF_vars(LeaseExpire)

MonotonicStorageEpoch ==
    storageEpoch <= epoch

TokenNeverExceedsEpoch ==
    \\A c \\in Clients : clientToken[c] <= epoch

EventualLockAvailable ==
    (holder # NULL) ~> (holder = NULL)
====
"""
    cfg = """SPECIFICATION Spec

CONSTANTS
    Clients = {c1, c2}
    MaxEpoch = 4
    NULL = NULL

INVARIANTS
    TypeOK
    MonotonicStorageEpoch
    TokenNeverExceedsEpoch

PROPERTIES
    EventualLockAvailable
"""
    return {
        "pattern": "lock",
        "module": mod,
        "summary": "Distributed lease lock with monotonic fencing tokens rejecting stale-holder writes after GC pauses or lease expiry.",
        "variables": ["holder", "epoch", "clientToken", "storageEpoch", "rejectedStale"],
        "invariants": ["TypeOK", "MonotonicStorageEpoch", "TokenNeverExceedsEpoch"],
        "properties": ["EventualLockAvailable"],
        "tla": tla,
        "cfg": cfg,
    }


def _pattern_queue(mod: str) -> dict[str, Any]:
    tla = f"""---- MODULE {mod} ----
EXTENDS Naturals, Sequences

CONSTANTS Items, Capacity, MaxProduced

VARIABLES queue, produced, consumed

vars == <<queue, produced, consumed>>

TypeOK ==
    /\\ queue \\in Seq(Items)
    /\\ Len(queue) <= Capacity
    /\\ produced \\in Seq(Items)
    /\\ consumed \\in Seq(Items)

Init ==
    /\\ queue = <<>>
    /\\ produced = <<>>
    /\\ consumed = <<>>

Enqueue(item) ==
    /\\ Len(queue) < Capacity
    /\\ Len(produced) < MaxProduced
    /\\ queue' = Append(queue, item)
    /\\ produced' = Append(produced, item)
    /\\ UNCHANGED consumed

Dequeue ==
    /\\ Len(queue) > 0
    /\\ consumed' = Append(consumed, Head(queue))
    /\\ queue' = Tail(queue)
    /\\ UNCHANGED produced

Idle ==
    /\\ Len(produced) = MaxProduced
    /\\ Len(queue) = 0
    /\\ UNCHANGED vars

Next ==
    \\/ \\E item \\in Items : Enqueue(item)
    \\/ Dequeue
    \\/ Idle

Spec ==
    Init /\\ [][Next]_vars /\\ WF_vars(Dequeue)

BoundedCapacity ==
    Len(queue) <= Capacity

FIFOConservation ==
    consumed \\o queue = produced

EventualDrain ==
    (Len(queue) > 0) ~> (Len(queue) = 0)
====
"""
    cfg = """SPECIFICATION Spec

CONSTANTS
    Items = {i1, i2}
    Capacity = 2
    MaxProduced = 4

INVARIANTS
    TypeOK
    BoundedCapacity
    FIFOConservation

PROPERTIES
    EventualDrain
"""
    return {
        "pattern": "queue",
        "module": mod,
        "summary": "Bounded concurrent FIFO producer-consumer queue verifying capacity bounds, exact item conservation, and eventual drain.",
        "variables": ["queue", "produced", "consumed"],
        "invariants": ["TypeOK", "BoundedCapacity", "FIFOConservation"],
        "properties": ["EventualDrain"],
        "tla": tla,
        "cfg": cfg,
    }


def _pattern_raft_election(mod: str) -> dict[str, Any]:
    tla = f"""---- MODULE {mod} ----
EXTENDS Naturals, FiniteSets

CONSTANTS Servers, MaxTerm, Nil

VARIABLES currentTerm, state, votedFor, votesGranted

vars == <<currentTerm, state, votedFor, votesGranted>>

Quorum == {{Q \\in SUBSET Servers : Cardinality(Q) * 2 > Cardinality(Servers)}}

TypeOK ==
    /\\ currentTerm \\in [Servers -> 0..MaxTerm]
    /\\ state \\in [Servers -> {{"Follower", "Candidate", "Leader"}}]
    /\\ votedFor \\in [Servers -> Servers \\cup {{Nil}}]
    /\\ votesGranted \\in [Servers -> SUBSET Servers]

Init ==
    /\\ currentTerm = [s \\in Servers |-> 0]
    /\\ state = [s \\in Servers |-> "Follower"]
    /\\ votedFor = [s \\in Servers |-> Nil]
    /\\ votesGranted = [s \\in Servers |-> {{}}]

StartElection(s) ==
    /\\ state[s] \\in {{"Follower", "Candidate"}}
    /\\ currentTerm[s] < MaxTerm
    /\\ currentTerm' = [currentTerm EXCEPT ![s] = @ + 1]
    /\\ state' = [state EXCEPT ![s] = "Candidate"]
    /\\ votedFor' = [votedFor EXCEPT ![s] = s]
    /\\ votesGranted' = [votesGranted EXCEPT ![s] = {{s}}]

CastVote(voter, cand) ==
    /\\ state[cand] = "Candidate"
    /\\ currentTerm[cand] > currentTerm[voter]
    /\\ currentTerm' = [currentTerm EXCEPT ![voter] = currentTerm[cand]]
    /\\ state' = [state EXCEPT ![voter] = "Follower"]
    /\\ votedFor' = [votedFor EXCEPT ![voter] = cand]
    /\\ votesGranted' = [votesGranted EXCEPT ![cand] = @ \\cup {{voter}}]

BecomeLeader(s) ==
    /\\ state[s] = "Candidate"
    /\\ votesGranted[s] \\in Quorum
    /\\ state' = [state EXCEPT ![s] = "Leader"]
    /\\ UNCHANGED <<currentTerm, votedFor, votesGranted>>

StepDown(s, higher) ==
    /\\ currentTerm[higher] > currentTerm[s]
    /\\ currentTerm' = [currentTerm EXCEPT ![s] = currentTerm[higher]]
    /\\ state' = [state EXCEPT ![s] = "Follower"]
    /\\ votedFor' = [votedFor EXCEPT ![s] = Nil]
    /\\ votesGranted' = [votesGranted EXCEPT ![s] = {{}}]

Next ==
    \\/ \\E s \\in Servers : StartElection(s) \\/ BecomeLeader(s)
    \\/ \\E v, c \\in Servers : CastVote(v, c) \\/ StepDown(v, c)

Spec ==
    Init /\\ [][Next]_vars /\\ \\A s \\in Servers : WF_vars(BecomeLeader(s))

ElectionSafety ==
    \\A s1, s2 \\in Servers :
        (state[s1] = "Leader" /\\ state[s2] = "Leader" /\\ currentTerm[s1] = currentTerm[s2])
        => s1 = s2

LeaderHasQuorum ==
    \\A s \\in Servers : state[s] = "Leader" => votesGranted[s] \\in Quorum

QuorumLeadsToLeader ==
    \\A s \\in Servers : (state[s] = "Candidate" /\\ votesGranted[s] \\in Quorum) ~> (state[s] = "Leader" \\/ state[s] = "Follower")
====
"""
    cfg = """SPECIFICATION Spec

CONSTANTS
    Servers = {s1, s2, s3}
    MaxTerm = 2
    Nil = Nil

INVARIANTS
    TypeOK
    ElectionSafety
    LeaderHasQuorum

PROPERTIES
    QuorumLeadsToLeader
"""
    return {
        "pattern": "raft-election",
        "module": mod,
        "summary": "Raft leader election protocol verifying ElectionSafety (at most one leader per term) and quorum validity.",
        "variables": ["currentTerm", "state", "votedFor", "votesGranted"],
        "invariants": ["TypeOK", "ElectionSafety", "LeaderHasQuorum"],
        "properties": ["QuorumLeadsToLeader"],
        "tla": tla,
        "cfg": cfg,
    }


def _pattern_idempotent_retry(mod: str) -> dict[str, Any]:
    tla = f"""---- MODULE {mod} ----
EXTENDS Naturals

CONSTANTS Keys, MaxRetries

VARIABLES retriesLeft, inFlight, seenKeys, appliedCount, clientAck

vars == <<retriesLeft, inFlight, seenKeys, appliedCount, clientAck>>

TypeOK ==
    /\\ retriesLeft \\in [Keys -> 0..MaxRetries]
    /\\ inFlight \\in SUBSET Keys
    /\\ seenKeys \\in SUBSET Keys
    /\\ appliedCount \\in [Keys -> 0..2]
    /\\ clientAck \\in SUBSET Keys

Init ==
    /\\ retriesLeft = [k \\in Keys |-> MaxRetries]
    /\\ inFlight = {{}}
    /\\ seenKeys = {{}}
    /\\ appliedCount = [k \\in Keys |-> 0]
    /\\ clientAck = {{}}

SendOrRetry(k) ==
    /\\ k \\notin clientAck
    /\\ retriesLeft[k] > 0
    /\\ retriesLeft' = [retriesLeft EXCEPT ![k] = @ - 1]
    /\\ inFlight' = inFlight \\cup {{k}}
    /\\ UNCHANGED <<seenKeys, appliedCount, clientAck>>

DropPacket(k) ==
    /\\ k \\in inFlight
    /\\ inFlight' = inFlight \\ {{k}}
    /\\ UNCHANGED <<retriesLeft, seenKeys, appliedCount, clientAck>>

ServerProcess(k) ==
    /\\ k \\in inFlight
    /\\ inFlight' = inFlight \\ {{k}}
    /\\ IF k \\notin seenKeys
       THEN /\\ seenKeys' = seenKeys \\cup {{k}}
            /\\ appliedCount' = [appliedCount EXCEPT ![k] = @ + 1]
       ELSE /\\ seenKeys' = seenKeys
            /\\ appliedCount' = appliedCount
    /\\ clientAck' = clientAck \\cup {{k}}
    /\\ UNCHANGED retriesLeft

ServerProcessDropAck(k) ==
    /\\ k \\in inFlight
    /\\ inFlight' = inFlight \\ {{k}}
    /\\ IF k \\notin seenKeys
       THEN /\\ seenKeys' = seenKeys \\cup {{k}}
            /\\ appliedCount' = [appliedCount EXCEPT ![k] = @ + 1]
       ELSE /\\ seenKeys' = seenKeys
            /\\ appliedCount' = appliedCount
    /\\ UNCHANGED <<retriesLeft, clientAck>>

Done ==
    /\\ \\A k \\in Keys : k \\in clientAck \\/ retriesLeft[k] = 0
    /\\ inFlight = {{}}
    /\\ UNCHANGED vars

Next ==
    \\/ \\E k \\in Keys :
        SendOrRetry(k) \\/ DropPacket(k) \\/ ServerProcess(k) \\/ ServerProcessDropAck(k)
    \\/ Done

Spec ==
    Init /\\ [][Next]_vars /\\ \\A k \\in Keys : WF_vars(ServerProcess(k))

ExactlyOnceExecution ==
    \\A k \\in Keys : appliedCount[k] <= 1

AckImpliesApplied ==
    \\A k \\in Keys : k \\in clientAck => appliedCount[k] = 1

InFlightEventuallyHandled ==
    \\A k \\in Keys : (k \\in inFlight) ~> (k \\notin inFlight)
====
"""
    cfg = """SPECIFICATION Spec

CONSTANTS
    Keys = {k1, k2}
    MaxRetries = 2

INVARIANTS
    TypeOK
    ExactlyOnceExecution
    AckImpliesApplied

PROPERTIES
    InFlightEventuallyHandled
"""
    return {
        "pattern": "idempotent-retry",
        "module": mod,
        "summary": "At-least-once network retries with server-side idempotency keys guaranteeing exactly-once side-effect application even under dropped ACKs.",
        "variables": ["retriesLeft", "inFlight", "seenKeys", "appliedCount", "clientAck"],
        "invariants": ["TypeOK", "ExactlyOnceExecution", "AckImpliesApplied"],
        "properties": ["InFlightEventuallyHandled"],
        "tla": tla,
        "cfg": cfg,
    }


def _pattern_2pc(mod: str) -> dict[str, Any]:
    tla = f"""---- MODULE {mod} ----
EXTENDS FiniteSets

CONSTANTS RM

VARIABLES rmState, tmState, tmPrepared, msgs

vars == <<rmState, tmState, tmPrepared, msgs>>

Messages ==
    [type : {{"Prepared"}}, rm : RM] \\cup [type : {{"Commit", "Abort"}}]

TypeOK ==
    /\\ rmState \\in [RM -> {{"working", "prepared", "committed", "aborted"}}]
    /\\ tmState \\in {{"init", "committed", "aborted"}}
    /\\ tmPrepared \\in SUBSET RM
    /\\ msgs \\in SUBSET Messages

Init ==
    /\\ rmState = [r \\in RM |-> "working"]
    /\\ tmState = "init"
    /\\ tmPrepared = {{}}
    /\\ msgs = {{}}

RMPrepare(r) ==
    /\\ rmState[r] = "working"
    /\\ rmState' = [rmState EXCEPT ![r] = "prepared"]
    /\\ msgs' = msgs \\cup {{[type |-> "Prepared", rm |-> r]}}
    /\\ UNCHANGED <<tmState, tmPrepared>>

RMChooseToAbort(r) ==
    /\\ rmState[r] = "working"
    /\\ rmState' = [rmState EXCEPT ![r] = "aborted"]
    /\\ UNCHANGED <<tmState, tmPrepared, msgs>>

TMRcvPrepared(r) ==
    /\\ tmState = "init"
    /\\ [type |-> "Prepared", rm |-> r] \\in msgs
    /\\ tmPrepared' = tmPrepared \\cup {{r}}
    /\\ UNCHANGED <<rmState, tmState, msgs>>

TMCommit ==
    /\\ tmState = "init"
    /\\ tmPrepared = RM
    /\\ tmState' = "committed"
    /\\ msgs' = msgs \\cup {{[type |-> "Commit"]}}
    /\\ UNCHANGED <<rmState, tmPrepared>>

TMAbort ==
    /\\ tmState = "init"
    /\\ tmState' = "aborted"
    /\\ msgs' = msgs \\cup {{[type |-> "Abort"]}}
    /\\ UNCHANGED <<rmState, tmPrepared>>

RMRcvCommitMsg(r) ==
    /\\ [type |-> "Commit"] \\in msgs
    /\\ rmState[r] # "committed"
    /\\ rmState' = [rmState EXCEPT ![r] = "committed"]
    /\\ UNCHANGED <<tmState, tmPrepared, msgs>>

RMRcvAbortMsg(r) ==
    /\\ [type |-> "Abort"] \\in msgs
    /\\ rmState[r] # "aborted"
    /\\ rmState' = [rmState EXCEPT ![r] = "aborted"]
    /\\ UNCHANGED <<tmState, tmPrepared, msgs>>

Terminated ==
    /\\ tmState \\in {{"committed", "aborted"}}
    /\\ \\A r \\in RM : rmState[r] \\in {{"committed", "aborted"}}
    /\\ UNCHANGED vars

Next ==
    \\/ TMCommit \\/ TMAbort \\/ Terminated
    \\/ \\E r \\in RM :
        RMPrepare(r) \\/ RMChooseToAbort(r) \\/ TMRcvPrepared(r)
        \\/ RMRcvCommitMsg(r) \\/ RMRcvAbortMsg(r)

Spec ==
    Init /\\ [][Next]_vars /\\ WF_vars(TMCommit) /\\ WF_vars(TMAbort)
    /\\ \\A r \\in RM : WF_vars(RMRcvCommitMsg(r)) /\\ WF_vars(RMRcvAbortMsg(r))

Consistency ==
    \\A r1, r2 \\in RM : ~(rmState[r1] = "aborted" /\\ rmState[r2] = "committed")

CommitRequiresAllPrepared ==
    tmState = "committed" => tmPrepared = RM

EventualTermination ==
    <>(tmState \\in {{"committed", "aborted"}})
====
"""
    cfg = """SPECIFICATION Spec

CONSTANTS
    RM = {r1, r2, r3}

INVARIANTS
    TypeOK
    Consistency
    CommitRequiresAllPrepared

PROPERTIES
    EventualTermination
"""
    return {
        "pattern": "2pc",
        "module": mod,
        "summary": "Classic Two-Phase Commit (2PC) atomic transaction coordinator guaranteeing all-or-nothing Consistency across Resource Managers.",
        "variables": ["rmState", "tmState", "tmPrepared", "msgs"],
        "invariants": ["TypeOK", "Consistency", "CommitRequiresAllPrepared"],
        "properties": ["EventualTermination"],
        "tla": tla,
        "cfg": cfg,
    }


def _pattern_rate_limiter(mod: str) -> dict[str, Any]:
    tla = f"""---- MODULE {mod} ----
EXTENDS Naturals

CONSTANTS Capacity, RefillRate, MaxRequests, MaxTicks

VARIABLES tokens, allowed, rejected, ticks

vars == <<tokens, allowed, rejected, ticks>>

Min(a, b) == IF a < b THEN a ELSE b

TypeOK ==
    /\\ tokens \\in 0..Capacity
    /\\ allowed \\in 0..MaxRequests
    /\\ rejected \\in 0..MaxRequests
    /\\ ticks \\in 0..MaxTicks

Init ==
    /\\ tokens = Capacity
    /\\ allowed = 0
    /\\ rejected = 0
    /\\ ticks = 0

AllowRequest ==
    /\\ tokens > 0
    /\\ allowed + rejected < MaxRequests
    /\\ tokens' = tokens - 1
    /\\ allowed' = allowed + 1
    /\\ UNCHANGED <<rejected, ticks>>

RejectRequest ==
    /\\ tokens = 0
    /\\ allowed + rejected < MaxRequests
    /\\ rejected' = rejected + 1
    /\\ UNCHANGED <<tokens, allowed, ticks>>

RefillTick ==
    /\\ ticks < MaxTicks
    /\\ tokens' = Min(Capacity, tokens + RefillRate)
    /\\ ticks' = ticks + 1
    /\\ UNCHANGED <<allowed, rejected>>

Finished ==
    /\\ ticks = MaxTicks
    /\\ allowed + rejected = MaxRequests
    /\\ UNCHANGED vars

Next ==
    AllowRequest \\/ RejectRequest \\/ RefillTick \\/ Finished

Spec ==
    Init /\\ [][Next]_vars /\\ WF_vars(RefillTick)

TokensWithinBounds ==
    tokens >= 0 /\\ tokens <= Capacity

AllowedWithinBudget ==
    allowed <= Capacity + (ticks * RefillRate)

EventualRefill ==
    (tokens = 0 /\\ ticks < MaxTicks) ~> (tokens > 0 \\/ ticks = MaxTicks)
====
"""
    cfg = """SPECIFICATION Spec

CONSTANTS
    Capacity = 3
    RefillRate = 1
    MaxRequests = 5
    MaxTicks = 3

INVARIANTS
    TypeOK
    TokensWithinBounds
    AllowedWithinBudget

PROPERTIES
    EventualRefill
"""
    return {
        "pattern": "rate-limiter",
        "module": mod,
        "summary": "Token Bucket rate limiter verifying strict token capacity bounds, cumulative throughput budget, and refill liveness.",
        "variables": ["tokens", "allowed", "rejected", "ticks"],
        "invariants": ["TypeOK", "TokensWithinBounds", "AllowedWithinBudget"],
        "properties": ["EventualRefill"],
        "tla": tla,
        "cfg": cfg,
    }


PATTERN_BUILDERS = {
    "mutex": ("TicketMutex", _pattern_mutex),
    "lock": ("FencedLeaseLock", _pattern_lock),
    "queue": ("BoundedFIFOQueue", _pattern_queue),
    "raft-election": ("RaftElection", _pattern_raft_election),
    "idempotent-retry": ("IdempotentRetry", _pattern_idempotent_retry),
    "2pc": ("TwoPhaseCommit", _pattern_2pc),
    "rate-limiter": ("TokenBucketRateLimiter", _pattern_rate_limiter),
}


def translate_pattern(pattern: str, module_override: str | None = None) -> dict[str, Any]:
    if pattern == "list":
        catalog = []
        for pat_key, (default_mod, fn) in PATTERN_BUILDERS.items():
            item = fn(default_mod)
            catalog.append({
                "pattern": pat_key,
                "default_module": default_mod,
                "summary": item["summary"],
                "variables": item["variables"],
                "invariants": item["invariants"],
                "properties": item["properties"],
            })
        return {"patterns": catalog, "count": len(catalog)}

    if pattern not in PATTERN_BUILDERS:
        valid = ", ".join(list(PATTERN_BUILDERS.keys()) + ["list"])
        raise ValueError(f"Unknown pattern '{pattern}'. Valid choices: {valid}")

    default_mod, builder = PATTERN_BUILDERS[pattern]
    mod_name = module_override or default_mod
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", mod_name):
        raise ValueError(f"Invalid TLA+ module identifier: '{mod_name}'")
    return builder(mod_name)


def format_translate_human(result: dict[str, Any]) -> str:
    if "patterns" in result:
        lines = ["=== Available TLA+ Distributed-Systems Patterns ==="]
        for p in result["patterns"]:
            lines.append(f"  - {p['pattern']:<18} (Module: {p['default_module']})")
            lines.append(f"      {p['summary']}")
            lines.append(f"      Invariants: {', '.join(p['invariants'])} | Liveness: {', '.join(p['properties'])}")
        return "\n".join(lines)

    lines = [
        f"=== TLA+ Pattern Scaffold: {result['pattern']} (MODULE {result['module']}) ===",
        f"Summary:    {result['summary']}",
        f"Invariants: {', '.join(result['invariants'])}",
        f"Properties: {', '.join(result['properties'])}",
        "",
        f"--- {result['module']}.tla ---",
        result["tla"].rstrip(),
        "",
        f"--- {result['module']}.cfg ---",
        result["cfg"].rstrip(),
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="tla_helper.py",
        description="TLA+ Model Checking Helper: parse & lint .tla specs, diagnose TLC counterexamples, generate .cfg files, and scaffold distributed-systems patterns.",
    )
    parser.add_argument("--version", action="version", version=f"%(prog)s {VERSION}")
    sub = parser.add_subparsers(dest="command", required=True)

    # 1. parse
    p_parse = sub.add_parser("parse", help="Parse a .tla module and run static pitfall lints.")
    p_parse.add_argument("spec", help="Path to the .tla specification file.")
    p_parse.add_argument("--human", action="store_true", help="Format output for human readability.")
    p_parse.add_argument("--strict", action="store_true", help="Exit with code 1 if any lint errors are found.")

    # 2. explain-tlc
    p_exp = sub.add_parser("explain-tlc", help="Parse TLC output, diff states, and diagnose failures.")
    p_exp.add_argument("log_file", nargs="?", help="Path to TLC stdout/stderr log file.")
    p_exp.add_argument("--stdin", action="store_true", help="Read TLC log from standard input.")
    p_exp.add_argument("--human", action="store_true", help="Format output for human readability.")

    # 3. gen-cfg
    p_cfg = sub.add_parser("gen-cfg", help="Generate a ready-to-run TLC .cfg and invariant/property templates.")
    p_cfg.add_argument("spec", help="Path to the .tla specification file.")
    p_cfg.add_argument("--output", "-o", help="Write the generated .cfg file atomically to this path.")
    p_cfg.add_argument("--use-init-next", action="store_true", help="Force INIT/NEXT instead of SPECIFICATION.")
    p_cfg.add_argument("--raw", action="store_true", help="Print only the raw .cfg text to stdout.")
    p_cfg.add_argument("--human", action="store_true", help="Format output with templates for human readability.")

    # 4. translate
    p_tr = sub.add_parser("translate", help="Emit idiomatic TLA+ specs & .cfg scaffolds for common patterns.")
    p_tr.add_argument(
        "--pattern", "-p",
        required=True,
        choices=list(PATTERN_BUILDERS.keys()) + ["list"],
        help="Distributed-systems pattern to generate (or 'list').",
    )
    p_tr.add_argument("--module", "-m", help="Override the generated TLA+ MODULE name.")
    p_tr.add_argument("--output-dir", "-o", help="Write <Module>.tla and <Module>.cfg atomically into this directory.")
    p_tr.add_argument("--raw", action="store_true", help="Print only the raw .tla specification text to stdout.")
    p_tr.add_argument("--human", action="store_true", help="Format output for human readability.")

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.command == "parse":
        spec_path = Path(args.spec)
        if not spec_path.is_file():
            print(f"Error: specification file not found: {spec_path}", file=sys.stderr)
            return 2
        source = spec_path.read_text(encoding="utf-8")
        result = parse_tla_source(source, str(spec_path))
        if args.human:
            print(format_parse_human(result))
        else:
            print(json.dumps(result, indent=2))
        if args.strict and result["summary"]["errors"] > 0:
            return 1
        return 0

    if args.command == "explain-tlc":
        if args.stdin:
            log_text = sys.stdin.read()
            source_label = "<stdin>"
        elif args.log_file:
            log_path = Path(args.log_file)
            if not log_path.is_file():
                print(f"Error: TLC log file not found: {log_path}", file=sys.stderr)
                return 2
            log_text = log_path.read_text(encoding="utf-8")
            source_label = str(log_path)
        else:
            print("Error: provide a <log_file> path or pass --stdin.", file=sys.stderr)
            return 2
        result = explain_tlc_log(log_text, source_label=source_label)
        if args.human:
            print(format_explain_human(result))
        else:
            print(json.dumps(result, indent=2))
        return 0

    if args.command == "gen-cfg":
        spec_path = Path(args.spec)
        if not spec_path.is_file():
            print(f"Error: specification file not found: {spec_path}", file=sys.stderr)
            return 2
        source = spec_path.read_text(encoding="utf-8")
        parsed = parse_tla_source(source, str(spec_path))
        result = generate_cfg_and_templates(parsed, use_init_next=args.use_init_next)
        if args.output:
            out_path = Path(args.output)
            atomic_write_text(out_path, result["cfg_content"])
            result["written_to"] = str(out_path)
        if args.raw:
            sys.stdout.write(result["cfg_content"])
        elif args.human:
            print(format_gencfg_human(result))
        else:
            print(json.dumps(result, indent=2))
        return 0

    if args.command == "translate":
        try:
            result = translate_pattern(args.pattern, module_override=args.module)
        except ValueError as exc:
            print(f"Error: {exc}", file=sys.stderr)
            return 2
        if args.output_dir and args.pattern != "list":
            out_dir = Path(args.output_dir)
            tla_path = out_dir / f"{result['module']}.tla"
            cfg_path = out_dir / f"{result['module']}.cfg"
            atomic_write_text(tla_path, result["tla"])
            atomic_write_text(cfg_path, result["cfg"])
            result["written_files"] = [str(tla_path), str(cfg_path)]
        if args.raw and args.pattern != "list":
            sys.stdout.write(result["tla"])
        elif args.human:
            print(format_translate_human(result))
        else:
            print(json.dumps(result, indent=2))
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
