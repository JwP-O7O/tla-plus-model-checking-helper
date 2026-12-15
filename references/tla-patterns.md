# TLA+ Patterns, English-to-TLA+ Translation & TLC Error Diagnosis Reference

A practical field reference for translating informal distributed-systems requirements into idiomatic TLA+ specifications, diagnosing TLC counterexamples, and avoiding classic formal-modeling pitfalls.

---

## 1. English-to-TLA+ Translation Catalog

| Plain-English Requirement | TLA+ Formal Expression | Category |
|---|---|---|
| "At most one process is in the critical section at a time" | `\A p, q \in Procs : (pc[p] = "crit" /\ pc[q] = "crit") => p = q` | Safety (`INVARIANT`) |
| "At most one leader per Raft term" | `\A s1, s2 \in Servers : (state[s1] = "Leader" /\ state[s2] = "Leader" /\ currentTerm[s1] = currentTerm[s2]) => s1 = s2` | Safety (`INVARIANT`) |
| "No two nodes disagree on a commit/abort decision" | `\A r1, r2 \in RM : ~(rmState[r1] = "aborted" /\ rmState[r2] = "committed")` | Safety (`INVARIANT`) |
| "Every request is applied at most once despite retries" | `\A k \in Keys : appliedCount[k] <= 1` | Safety (`INVARIANT`) |
| "Queue never exceeds capacity and preserves FIFO order" | `Len(queue) <= Capacity /\ (consumed \o queue = produced)` | Safety (`INVARIANT`) |
| "Token bucket never goes negative or above burst cap" | `tokens >= 0 /\ tokens <= Capacity` | Safety (`INVARIANT`) |
| "Monotonic fencing epoch on storage" | `[][storageEpoch' >= storageEpoch]_vars` | Action Property (`PROPERTY`) |
| "Every waiting process eventually enters the critical section" | `\A p \in Procs : (pc[p] = "waiting") ~> (pc[p] = "crit")` | Liveness (`PROPERTY`) |
| "System eventually reaches a terminal decision" | `<>(tmState \in {"committed", "aborted"})` | Liveness (`PROPERTY`) |
| "If the queue is non-empty, it eventually drains" | `(Len(queue) > 0) ~> (Len(queue) = 0)` | Liveness (`PROPERTY`) |
| "An action cannot be ignored forever if continuously enabled" | `WF_vars(Action)` | Weak Fairness (in `Spec`) |
| "An action cannot be ignored forever if repeatedly enabled" | `SF_vars(Action)` | Strong Fairness (in `Spec`) |
| "Atomically update one map entry while keeping others intact" | `pc' = [pc EXCEPT ![p] = "crit"]` | Function Update |
| "Leave all other state variables unmodified" | `UNCHANGED <<ticket, serving>>` | Frame Condition |
| "Pick a majority quorum of servers" | `Quorum == {Q \in SUBSET Servers : Cardinality(Q) * 2 > Cardinality(Servers)}` | Quorum Helper |
| "Network can drop, duplicate, or reorder messages" | Model network as a `SUBSET Messages` set (`msgs' = msgs \cup {m}`), never a FIFO queue unless TCP ordering is guaranteed | Network Abstraction |

---

## 2. Built-In `translate` Pattern Catalog

Generate any of these ready-to-check specs + `.cfg` files via `python3 scripts/tla_helper.py translate --pattern <name>`:

1. **`mutex` (`TicketMutex`)** — FIFO ticket-based mutual exclusion for `N` processes. Verifies `TypeOK`, `MutualExclusion`, and starvation-free `EventualEntry`.
2. **`lock` (`FencedLeaseLock`)** — Distributed lease lock with monotonic fencing tokens preventing stale-holder storage corruption after GC pauses or lease expiry. Verifies `TypeOK`, `MonotonicStorageEpoch`, `TokenNeverExceedsEpoch`, and `EventualLockAvailable`.
3. **`queue` (`BoundedFIFOQueue`)** — Bounded concurrent FIFO producer-consumer queue. Verifies `TypeOK`, `BoundedCapacity`, `FIFOConservation`, and `EventualDrain`.
4. **`raft-election` (`RaftElection`)** — Raft leader election with term progression and quorum votes. Verifies `TypeOK`, `ElectionSafety`, `LeaderHasQuorum`, and `QuorumLeadsToLeader`.
5. **`idempotent-retry` (`IdempotentRetry`)** — At-least-once network retries with server-side idempotency keys under dropped packets and dropped ACKs. Verifies `TypeOK`, `ExactlyOnceExecution`, `AckImpliesApplied`, and `InFlightEventuallyHandled`.
6. **`2pc` (`TwoPhaseCommit`)** — Classic Two-Phase Commit atomic transaction coordinator. Verifies `TypeOK`, `Consistency`, `CommitRequiresAllPrepared`, and `EventualTermination`.
7. **`rate-limiter` (`TokenBucketRateLimiter`)** — Token bucket rate limiter with discrete refill ticks. Verifies `TypeOK`, `TokensWithinBounds`, `AllowedWithinBudget`, and `EventualRefill`.

---

## 3. Common TLC Error Diagnosis & Fixes

### A. `Error: Invariant <Name> is violated.`
- **What it means:** TLC found a shortest-path state trace from `Init` to a reachable state where `<Name>` evaluates to `FALSE`.
- **How to read the trace:** Run `explain-tlc` to inspect the exact variable diff on the final transition `State k-1 -> State k` and the action `<ActionName line ...>` that fired.
- **Root causes & fixes:**
  1. **Missing or weak guard:** `<ActionName>` fired in a state where it should have been disabled. Strengthen its unprimed precondition.
  2. **Non-atomic check-then-act (interleaving bug):** Two processes read the same state in `State i` and `State i+1`, then both mutate in `State i+2`. Introduce a lock, CAS/version check, or fencing epoch.
  3. **Violated at `State 1`:** `Init` itself does not satisfy `TypeOK` or the safety invariant. Fix initial values.
  4. **Missing `UNCHANGED`:** An unconstrained variable jumped to an arbitrary illegal value (TLC usually throws an evaluation error first, or explores unintended values if bounded by `\in`).

### B. `Error: Deadlock reached.`
- **What it means:** At the final state in the trace, **every** disjunct in `Next` evaluates to `FALSE` (no next transition is enabled).
- **Root causes & fixes:**
  1. **Intentional termination:** Bounded models (e.g., `MaxRequests` reached) legitimately stop. Add an explicit terminating stuttering disjunct `Done == (finishedCondition) /\ UNCHANGED vars` to `Next`, or pass `-deadlock` to TLC (or `CHECK_DEADLOCK FALSE` in `.cfg`).
  2. **Accidental lockup / resource exhaustion:** Inspect the final state's variable snapshot against every guard in `Next`. Common culprits: circular lock acquisition, missing lease-expiry/timeout transition, or an unsatisfiable double-assignment (`x' = 1 /\ x' = 2`).

### C. `Error: Temporal properties were violated.`
TLC prints an infinite counterexample in one of two shapes:

1. **Stuttering tail (`State K: Stuttering`):**
   - **Cause:** Your `Spec` allows `[][Next]_vars` stuttering steps forever without requiring progress.
   - **Fix:** Add weak fairness `WF_vars(Action)` (or `WF_vars(Next)`) to `Spec`.
2. **Lasso cycle (`Back to state N: <Action ...>`):**
   - **Cause:** A finite sequence of actions loops forever (`State N -> ... -> State M -> State N`), starving a pending process or livelocking the protocol.
   - **Fix (Fairness gap):** If the starved action is enabled on *some* states of the cycle (repeatedly, not continuously), `WF_vars` is insufficient — upgrade to strong fairness `SF_vars(Action)`.
   - **Fix (Real livelock bug):** If the protocol genuinely allows symmetric livelock (e.g., two candidates endlessly bumping terms in split elections, or competing locks retrying synchronously), redesign with tie-breaking, FIFO tickets, or bounded backoff.

### D. Runtime Evaluation Errors (`Attempted to apply...`, `DOMAIN`, `Head(<<>>)`)
- **Causes:** Indexing `f[k]` when `k \notin DOMAIN f`, calling `Head(seq)` / `Tail(seq)` when `Len(seq) = 0`, or comparing incompatible TLA+ values (e.g. `NULL < 1`).
- **Fix:** Always place `TypeOK` as the **first** `INVARIANT` in `.cfg`, guard `Len(q) > 0` before `Head(q)`/`Tail(q)`, and guard `x # NULL` before arithmetic comparisons.

---

## 4. Top TLA+ Modeling Pitfalls

1. **Forgetting `UNCHANGED` (Frame Problem):** Every action MUST constrain every declared `VARIABLE`, either by priming it (`v' = ...`) or listing it in `UNCHANGED`. Use a tuple helper `vars == <<v1, v2, v3>>` for `UNCHANGED vars` and `[][Next]_vars`.
2. **Omitting `TypeOK`:** TLA+ is dynamically typed. Without `TypeOK` checked as an invariant, typos like `"commited"` vs `"committed"` or sets mixed with functions pass silently until deep in the state graph.
3. **Writing `[]Next` instead of `[][Next]_vars`:** Non-stuttering specs break refinement mappings and composition. Always subscript with `_vars`.
4. **Checking Liveness with `SYMMETRY`:** TLC warns that `SYMMETRY` reduction can miss liveness counterexamples. Run safety checks with `SYMMETRY`, then run liveness checks without `SYMMETRY` (on a smaller model size).
5. **Unbounded Integers / Sequences:** TLC explores finite graphs. Always bound counters (`MaxEpoch`, `MaxTerm`, `MaxProduced`) and queue sizes (`Capacity`) via `CONSTANTS` in `.cfg`, and scale up gradually (`2 -> 3 -> 4`).
6. **Vacuous Passing Specs:** A spec whose `Init` is unsatisfiable or whose key action is never enabled trivially passes all safety invariants! Always run a quick **reachability sanity check** by temporarily negating a goal state as an invariant (`NotGoal == ~(state = "Leader")`) and confirming TLC *fails* with a valid trace to that goal.
7. **Priming Inside `Init` or `INVARIANT`:** State predicates must only reference unprimed variables. Expressions with `v'` are action formulas and belong in `Next` or `PROPERTY` (`[][ActionProp]_vars`).
