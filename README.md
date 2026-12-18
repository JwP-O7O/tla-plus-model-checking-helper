# TLA+ Model Checking Helper

[![CI](https://github.com/JwP-O7O/tla-plus-model-checking-helper/actions/workflows/ci.yml/badge.svg)](https://github.com/JwP-O7O/tla-plus-model-checking-helper/actions/workflows/ci.yml)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-3776AB?logo=python&logoColor=white)](https://www.python.org/)
[![License: MIT](https://img.shields.io/badge/license-MIT-green.svg)](LICENSE)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-zero%20(stdlib%20only)-brightgreen)](scripts/tla_helper.py)

**A zero-dependency CLI toolkit and Agent Skill for linting TLA+ specifications, diagnosing TLC counterexamples with state-by-state variable diffs, generating `.cfg` files, and scaffolding distributed-systems patterns.**

Built entirely on the **Python 3.10+ standard library** (zero `pip` installs, zero network calls, zero shell execution, atomic file writes). Works standalone from the terminal or directly as an [Agent Skill (`SKILL.md`)](SKILL.md) in **Claude Code**, **Cursor**, **Codex CLI**, **Gemini CLI**, and **Antigravity**.

![TLA+ Model Checking Helper live CLI demo](assets/tla-helper-demo.gif)

---

## What It Does

`scripts/tla_helper.py` exposes four subcommands — all outputting structured JSON by default (for automated agent repair loops) and supporting `--human` for readable terminal output:

| Subcommand | Purpose | Key Capabilities |
|---|---|---|
| **`parse`** | Parse & statically lint `.tla` modules | Extracts `MODULE`, `EXTENDS`, `CONSTANTS`, `VARIABLES`, actions, invariants, and temporal formulas; catches `MISSING_UNCHANGED` (with tuple-alias expansion like `vars == <<a, b>>`), `UNGUARDED_PRIMED_VAR`, `MISSING_TYPE_OK`, `MISSING_FAIRNESS_ON_LIVENESS`, `PRIMED_IN_INIT`, `PRIMED_IN_INVARIANT`, `UNDECLARED_PRIMED_VAR`, `UNUSED_VARIABLE`, `SPEC_MISSING_STUTTERING`, `DUPLICATE_PRIME_ASSIGNMENT`. Supports `--strict` (exit code `1` on lint errors). |
| **`explain-tlc`** | Diagnose TLC model checker logs | Classifies `INVARIANT_VIOLATION`, `DEADLOCK`, `LIVENESS_VIOLATION`, `ACTION_PROPERTY_VIOLATION`, `EVALUATION_ERROR`, `ASSERTION_FAILURE`, `CONFIG_OR_PARSE_ERROR`, or `SUCCESS`; computes exact state-by-state variable diffs (including multi-line functions/records), detects stuttering vs cyclic `Back to state N` lasso loops, and emits concrete fix suggestions. Reads from file or `--stdin`. |
| **`gen-cfg`** | Generate TLC `.cfg` & test templates | Emits a ready-to-run `.cfg` (`SPECIFICATION` or `--use-init-next`), finite `CONSTANTS` defaults, `INVARIANTS`, `PROPERTIES`, symmetry reduction hints, plus `TypeOK`, `SafetyInvariant`, `LivenessProperty`, `FairSpec`, and non-vacuity `reachability_test` templates. Supports `--raw` and atomic `--output`. |
| **`translate`** | Scaffold distributed-systems specs | Generates complete, lint-clean `.tla` + `.cfg` scaffolds for 7 classic concurrency/distributed-systems patterns, with optional `--module` renaming, `--raw` stdout, or atomic `--output-dir` writing. |

### Built-in Distributed-Systems Patterns (`translate`)

| Pattern | Default Module | Safety Invariants | Liveness Property |
|---|---|---|---|
| `mutex` | `TicketMutex` | `TypeOK`, `MutualExclusion` | `EventualEntry` |
| `lock` | `FencedLeaseLock` | `TypeOK`, `MonotonicStorageEpoch`, `TokenNeverExceedsEpoch` | `EventualLockAvailable` |
| `queue` | `BoundedFIFOQueue` | `TypeOK`, `BoundedCapacity`, `FIFOConservation` | `EventualDrain` |
| `raft-election` | `RaftElection` | `TypeOK`, `ElectionSafety`, `LeaderHasQuorum` | `QuorumLeadsToLeader` |
| `idempotent-retry` | `IdempotentRetry` | `TypeOK`, `ExactlyOnceExecution`, `AckImpliesApplied` | `InFlightEventuallyHandled` |
| `2pc` | `TwoPhaseCommit` | `TypeOK`, `Consistency`, `CommitRequiresAllPrepared` | `EventualTermination` |
| `rate-limiter` | `TokenBucketRateLimiter` | `TypeOK`, `TokensWithinBounds`, `AllowedWithinBudget` | `EventualRefill` |

---

## Quickstart (Install as an Agent Skill)

**Requirement:** Python 3.10+ (standard library only).

Clone this repository directly into your agent runtime's skills directory:

| Runtime | Install Command |
|---|---|
| **Universal (`~/.agents/skills`)** | `git clone https://github.com/JwP-O7O/tla-plus-model-checking-helper.git ~/.agents/skills/tla-plus-model-checking-helper` |
| **Claude Code** | `git clone https://github.com/JwP-O7O/tla-plus-model-checking-helper.git ~/.claude/skills/tla-plus-model-checking-helper` *(or `.claude/skills/tla-plus-model-checking-helper` per-project)* |
| **Cursor** | `git clone https://github.com/JwP-O7O/tla-plus-model-checking-helper.git .cursor/skills/tla-plus-model-checking-helper` *(or `~/.agents/skills/tla-plus-model-checking-helper`)* |
| **Codex CLI** | `git clone https://github.com/JwP-O7O/tla-plus-model-checking-helper.git ~/.agents/skills/tla-plus-model-checking-helper` |
| **Gemini CLI** | `git clone https://github.com/JwP-O7O/tla-plus-model-checking-helper.git ~/.gemini/skills/tla-plus-model-checking-helper` |
| **Antigravity** | `git clone https://github.com/JwP-O7O/tla-plus-model-checking-helper.git ~/.agents/skills/tla-plus-model-checking-helper` |

Or download the skill package directly from the [GitHub Releases](https://github.com/JwP-O7O/tla-plus-model-checking-helper/releases) page or the [free Agensi.io listing](https://agensi.io/skills/tla-model-checking-helper-spec-linter-tlc-debugger).

---

## CLI Examples (Real Captured Output)

### 1. Parse & Statically Lint a Buggy Spec

```bash
python3 scripts/tla_helper.py parse examples/BrokenCounter.tla --human
```

```text
=== TLA+ Parse & Lint Report: MODULE BrokenCounter ===
File:       examples/BrokenCounter.tla
EXTENDS:    Naturals
CONSTANTS:  Max
VARIABLES:  count, flag
Core Ops:   Init=Init  Next=Next  Spec=Spec  TypeOK=-
Actions:    Increment, Toggle
Invariants: Bounded
Temporal:   Spec([]), Done(<>)

Lint Status: ERRORS (1 error(s), 3 warning(s), 0 info)
  [WARNING] MISSING_TYPE_OK (L1): No `TypeOK` (or `TypeInv`) type-invariant operator defined.
         Fix: Add `TypeOK == /\ var1 \in Domain1 /\ ...` and list `INVARIANT TypeOK` in your .cfg.
  [ERROR] MISSING_UNCHANGED (L12 [Increment]): Action `Increment` modifies count but leaves variable(s) flag unconstrained (missing UNCHANGED).
         Fix: Add `/\ UNCHANGED flag` to `Increment` (or explicitly assign primed values).
  [WARNING] UNGUARDED_PRIMED_VAR (L12 [Increment]): Action `Increment` updates primed variable(s) (count) without an apparent unprimed enabling guard.
         Fix: Add a state precondition (e.g. `/\ state = "ready"` or bound check) before primed updates in `Increment`.
  [WARNING] MISSING_FAIRNESS_ON_LIVENESS (L20 [Spec]): Liveness property (Done) defined without any `WF_` or `SF_` fairness condition. TLC will trivially falsify liveness via infinite stuttering.
         Fix: Add weak or strong fairness to `Spec`, e.g. `Spec == Init /\ [][Next]_vars /\ WF_vars(Next)`.
```

### 2. Explain & Diff a TLC Counterexample Log

```bash
python3 scripts/tla_helper.py explain-tlc examples/tlc_invariant_violation.log --human
# Or pipe live TLC output directly:
# java -cp tla2tools.jar tlc2.TLC -config MySpec.cfg MySpec.tla 2>&1 | python3 scripts/tla_helper.py explain-tlc --stdin --human
```

```text
=== TLC Counterexample Diagnosis (INVARIANT_VIOLATION) ===
Headline:   Error: Invariant Bounded is violated
Property:   Bounded
Search:     4 generated, 4 distinct

Root Cause: Invariant `Bounded` broke at State 4 via action `Increment` (BrokenCounter L12). Triggering mutation: count: 1 -> 2.

State-by-State Trace Diff (4 states):
  State 1: <Initial predicate>
    init  count = 0
    init  flag = FALSE
  State 2: <Toggle> [BrokenCounter:L14]
    DIFF  flag: FALSE  -->  TRUE
    same  (count)
  State 3: <Increment> [BrokenCounter:L12]
    DIFF  count: 0  -->  1
    same  (flag)
  State 4: <Increment> [BrokenCounter:L12]
    DIFF  count: 1  -->  2
    same  (flag)

Recommended Fixes:
  1. Strengthen the enabling guard in `Increment` so this transition cannot fire when `Bounded` would be invalidated.
  2. Check whether `Increment` performs a non-atomic check-then-act across multiple states (interleaving bug) or omits an `UNCHANGED` clause.
  3. Verify `Bounded` itself matches the intended specification and isn't overly strict on intermediate states.
```

### 3. Generate a TLC `.cfg` File

```bash
python3 scripts/tla_helper.py gen-cfg examples/TicketMutex.tla --raw
```

```text
\* TLC Model Checker Configuration for MODULE TicketMutex
\* Generated by tla_helper.py v1.0.0

SPECIFICATION Spec

CONSTANTS
    Procs = {p1, p2, p3}
    MaxTicket = 3

INVARIANTS
    TypeOK
    MutualExclusion

PROPERTIES
    EventualEntry

\* Optional state-space reduction (requires `EXTENDS TLC` and `Symmetry == Permutations(Procs)`):
\* SYMMETRY Symmetry

\* Optional deadlock check override (only for intentionally terminating specs):
\* CHECK_DEADLOCK FALSE
```

### 4. Scaffold a Distributed-Systems Pattern

```bash
python3 scripts/tla_helper.py translate --pattern raft-election --output-dir ./specs/
```

Writes lint-clean `specs/RaftElection.tla` and `specs/RaftElection.cfg` atomically to disk. Pass `--module CustomName` to rename the module or `--pattern list --human` to inspect all 7 built-in patterns.

---

## Repository Layout

```text
tla-plus-model-checking-helper/
├── SKILL.md                          # Agent Skills specification & workflow guide
├── scripts/
│   └── tla_helper.py                 # Zero-dependency CLI (Python 3.10+ stdlib)
├── references/
│   └── tla-patterns.md               # Formal-verification idioms & English-to-TLA+ guide
├── examples/
│   ├── BrokenCounter.tla             # Sample buggy spec for linter demos
│   ├── TicketMutex.tla               # Lint-clean ticket mutex specification
│   ├── TicketMutex.cfg               # TLC configuration for TicketMutex
│   └── tlc_invariant_violation.log   # Sample TLC counterexample log
├── tests/
│   └── test_tla_helper.py            # Unittest & CLI integration test suite
├── assets/
│   └── tla-helper-demo.gif           # Animated CLI demo rendered from real runs
└── .github/workflows/ci.yml          # GitHub Actions CI matrix (Python 3.10–3.13)
```

---

## Running Tests

```bash
python3 -m unittest discover -s tests -v
```

Zero external test runners or packages required.

---

## Security & Determinism Guarantees

- **Zero external dependencies:** Pure Python 3.10+ standard library only.
- **Zero network calls & zero shell execution:** No `socket`, `urllib`, `http`, or `subprocess` imports in `scripts/tla_helper.py`.
- **Atomic file writes:** `--output` and `--output-dir` write via `tempfile` + `os.fsync` + `os.replace`.

---

## Related Tools (OrionX Agent Stack)

- **Free Agensi.io Listing:** [TLA+ Model Checking Helper on Agensi.io](https://agensi.io/skills/tla-model-checking-helper-spec-linter-tlc-debugger)
- **Other Free MIT Open-Source Skills (Pure Python 3.10+ stdlib):**
  - **[Session Handoff Context Pack](https://github.com/JwP-O7O/session-handoff-context-pack)** *(MIT / Free)* — Packs a compact, secret-safe `HANDOFF.md` snapshot of git state, diffs, TODOs, opt-in tests, and open workboard tasks, prints a ready-to-paste resume prompt, and verifies freshness.
  - **[Swarm Coordinator](https://github.com/JwP-O7O/swarm-coordinator-oss)** *(MIT / Free)* — File-locked `#seq` shared message board for coordinating 2–5 parallel AI coding agents with disjoint file ownership, `#area` channels, read-only verifiers, and deterministic stall checks.
- **All-in-One Suite ($29 one-time):** **[Autonomous Agent Stack](https://agensi.io/skills/autonomous-agent-stack-full-lifecycle-orchestrator)** — Batteries-included v1.1.0 bundle combining Macro DAG Workboard, Meso Swarm Coordinator, Micro Teamwork Gated Delivery, and `stack_bridge.py`.
- **Full 6-Skill Showcase & Live-CLI Demos:** [orionx.nl/agent-stack](https://orionx.nl/agent-stack/?utm_source=github&utm_medium=readme&utm_campaign=launch-dec2026&utm_content=tla-plus-model-checking-helper)

---

## License

MIT License — see [LICENSE](LICENSE).
