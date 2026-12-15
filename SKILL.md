---
name: tla-plus-model-checking-helper
description: "Parse and statically lint TLA+ specifications, diagnose TLC model checker counterexamples with exact state-by-state variable diffs and lasso-loop analysis, generate ready-to-run TLC .cfg files and invariant/property templates, and scaffold idiomatic TLA+ specs for distributed-systems patterns (mutex, fenced lock, FIFO queue, Raft election, idempotent retry, 2PC, token-bucket rate limiter). Zero external dependencies; pure Python 3.10+ stdlib."
license: MIT
version: "1.0.0"
compatibility: "Requires Python 3.10+ (standard library only; zero external dependencies, zero network calls). Works with Claude Code, Cursor, Codex CLI, Gemini CLI, Antigravity, and any Agent Skills (SKILL.md) environment."
metadata:
  author: "JwP (O7O)"
  tags: "tla+,tlc,formal-verification,model-checking,distributed-systems,invariants,concurrency"
---

# TLA+ Model Checking Helper

A zero-dependency Python 3.10+ CLI toolkit (`scripts/tla_helper.py`) and formal-verification reference (`references/tla-patterns.md`) for writing, linting, configuring, and debugging **TLA+** specifications and **TLC** model checker counterexamples.

## When to Use

Activate this skill when:
- Writing or reviewing a `.tla` specification and checking for static modeling pitfalls (`UNCHANGED` omissions, missing `TypeOK`, unguarded primed variables, missing `WF_`/`SF_` fairness on liveness properties, primed variables inside `Init`/invariants).
- Debugging TLC model checker output (`Error: Invariant ... is violated`, `Error: Deadlock reached`, `Error: Temporal properties were violated`, stuttering tails, or `Back to state N` lasso cycles) and needing exact **state-by-state variable diffs** plus root-cause fix recommendations.
- Generating a ready-to-run TLC `.cfg` file (with `SPECIFICATION`/`INIT`/`NEXT`, `CONSTANTS` defaults, `INVARIANTS`, `PROPERTIES`, symmetry hints) and invariant/property test templates.
- Translating common distributed-systems concurrency patterns (`mutex`, `lock`, `queue`, `raft-election`, `idempotent-retry`, `2pc`, `rate-limiter`) from plain English into idiomatic, lint-clean TLA+ specs and `.cfg` files.

## CLI Quickstart

Resolve `<CLI>` to `<SKILL_DIR>/scripts/tla_helper.py`. Every subcommand emits structured JSON by default (ideal for agents) and supports `--human` for clean terminal output.

### 1. Parse & Statically Lint a `.tla` Specification
```bash
CLI="<SKILL_DIR>/scripts/tla_helper.py"

# Structured JSON output (extracts MODULE, EXTENDS, CONSTANTS, VARIABLES, operators, temporal ops, lints)
python3 "$CLI" parse path/to/MySpec.tla

# Human-readable report + strict non-zero exit on lint errors
python3 "$CLI" parse path/to/MySpec.tla --human --strict
```

**Static pitfall checks performed:**
- `MISSING_MODULE_HEADER` — Missing `---- MODULE Name ----` or `====` delimiters.
- `MISSING_INIT_OR_NEXT` — Missing `Init` or `Next` state-machine operators.
- `MISSING_TYPE_OK` — No `TypeOK` / `TypeInv` type-invariant defined.
- `MISSING_UNCHANGED` — Action primes some variables but omits `UNCHANGED` for other declared variables (automatically expands variable tuple aliases such as `vars == <<a, b, c>>`).
- `UNGUARDED_PRIMED_VAR` — Action updates primed variables without an enabling unprimed precondition.
- `PRIMED_IN_INIT` / `PRIMED_IN_INVARIANT` — Illegal primed variables inside `Init` or state invariants.
- `UNDECLARED_PRIMED_VAR` / `UNUSED_VARIABLE` — Typo in primed identifier or dead state variable.
- `MISSING_FAIRNESS_ON_LIVENESS` — `<>` or `~>` liveness property defined without `WF_` or `SF_` fairness.
- `SPEC_MISSING_STUTTERING` — `Spec` uses `[]Next` instead of stuttering-invariant `[][Next]_vars`.
- `DUPLICATE_PRIME_ASSIGNMENT` — Same variable assigned twice in a single conjunction block.

### 2. Explain & Diff a TLC Counterexample Log
```bash
# Diagnose a saved TLC output log
python3 "$CLI" explain-tlc tlc_output.log --human

# Or pipe live TLC output directly via --stdin
java -cp tla2tools.jar tlc2.TLC -config MySpec.cfg MySpec.tla 2>&1 | python3 "$CLI" explain-tlc --stdin --human

# JSON output for programmatic agent repair loops
python3 "$CLI" explain-tlc tlc_output.log
```

**What `explain-tlc` computes:**
- Classifies error type: `INVARIANT_VIOLATION`, `DEADLOCK`, `LIVENESS_VIOLATION`, `ACTION_PROPERTY_VIOLATION`, `EVALUATION_ERROR`, `ASSERTION_FAILURE`, `CONFIG_OR_PARSE_ERROR`, or `SUCCESS`.
- Parses every `State N: <Action ...>`, `State N: Stuttering`, and `Back to state N: <Action ...>` entry (including multi-line records, sets, and functions).
- Computes exact **state-by-state variable diffs** (`changed: {var: {before, after}}`, `unchanged: [...]`).
- Detects **lasso loops** (distinguishing stuttering loops vs unfair action cycles) and outputs tailored root-cause diagnosis + concrete fix suggestions.

### 3. Generate a TLC `.cfg` & Invariant/Property Test Templates
```bash
# Inspect generated .cfg + TypeOK/Safety/Liveness/Reachability templates
python3 "$CLI" gen-cfg MySpec.tla --human

# Write MySpec.cfg atomically to disk
python3 "$CLI" gen-cfg MySpec.tla --output MySpec.cfg

# Emit raw .cfg text only (or force INIT/NEXT mode)
python3 "$CLI" gen-cfg MySpec.tla --raw --use-init-next
```

### 4. Scaffold Distributed-Systems Patterns (`translate`)
```bash
# List all 7 built-in distributed-systems patterns
python3 "$CLI" translate --pattern list --human

# Emit a complete, lint-clean TLA+ module + .cfg scaffold into a directory
python3 "$CLI" translate --pattern raft-election --output-dir ./specs/

# Override the module name or emit raw .tla to stdout
python3 "$CLI" translate --pattern 2pc --module Payment2PC --raw
```

**Available patterns:** `mutex`, `lock`, `queue`, `raft-election`, `idempotent-retry`, `2pc`, `rate-limiter`, `list`.

## Recommended Agent Verification Workflow

1. **Scaffold or Load:** Use `translate --pattern <p>` to bootstrap a known distributed-systems pattern, or open an existing `.tla` file. Consult [tla-patterns.md](references/tla-patterns.md) when mapping custom English requirements to TLA+.
2. **Static Pre-Flight:** Run `parse <spec.tla> --strict` BEFORE invoking TLC to catch missing `UNCHANGED`, unguarded primes, missing `TypeOK`, and missing fairness immediately.
3. **Configure Model:** Run `gen-cfg <spec.tla> --output <Mod>.cfg` to produce a ready-to-run TLC configuration with finite constant bounds and symmetry hints.
4. **Diagnose Counterexamples:** Whenever TLC fails, feed its output into `explain-tlc` to get exact state-by-state diffs, lasso-loop detection, and concrete guard/fairness repair steps — then iterate until TLC reports `No error has been found.`
5. **Confirm Non-Vacuity:** Use the `reachability_test` template from `gen-cfg` to verify target states are genuinely reachable.

## Security & Determinism Guarantees

- **Zero external dependencies:** Pure Python 3.10+ standard library only.
- **Zero network calls & zero shell execution:** No HTTP/socket imports and no subprocess shell invocations.
- **Atomic file writes:** `--output` and `--output-dir` write via `tempfile` + `os.fsync` + `os.replace`.
