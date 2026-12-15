"""Unit and CLI integration tests for scripts/tla_helper.py (stdlib only)."""

from __future__ import annotations

import ast
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
EXAMPLES_DIR = REPO_ROOT / "examples"
CLI_PATH = SCRIPTS_DIR / "tla_helper.py"

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import tla_helper  # noqa: E402


def run_cli(*args: str, stdin_text: str | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(CLI_PATH), *args],
        input=stdin_text,
        capture_output=True,
        text=True,
        check=False,
    )


class TlaHelperTestCase(unittest.TestCase):
    def test_parse_clean_ticket_mutex(self) -> None:
        spec_path = EXAMPLES_DIR / "TicketMutex.tla"
        result = tla_helper.parse_tla_source(spec_path.read_text(encoding="utf-8"), str(spec_path))

        self.assertEqual(result["module"], "TicketMutex")
        self.assertEqual(result["extends"], ["Naturals"])
        self.assertEqual(result["constants"], ["Procs", "MaxTicket"])
        self.assertEqual(result["variables"], ["pc", "ticket", "serving"])
        self.assertEqual(result["special_operators"]["init"], "Init")
        self.assertEqual(result["special_operators"]["next"], "Next")
        self.assertEqual(result["special_operators"]["spec"], "Spec")
        self.assertEqual(result["special_operators"]["type_ok"], "TypeOK")
        self.assertIn("MutualExclusion", result["invariants"])
        self.assertEqual(result["summary"]["errors"], 0)
        self.assertEqual(result["summary"]["warnings"], 0)
        self.assertEqual(result["lints"], [])

    def test_parse_broken_counter_lints(self) -> None:
        spec_path = EXAMPLES_DIR / "BrokenCounter.tla"
        result = tla_helper.parse_tla_source(spec_path.read_text(encoding="utf-8"), str(spec_path))

        self.assertEqual(result["module"], "BrokenCounter")
        codes = {item["code"] for item in result["lints"]}
        self.assertIn("MISSING_TYPE_OK", codes)
        self.assertIn("MISSING_UNCHANGED", codes)
        self.assertIn("UNGUARDED_PRIMED_VAR", codes)
        self.assertIn("MISSING_FAIRNESS_ON_LIVENESS", codes)
        self.assertGreaterEqual(result["summary"]["errors"], 1)
        self.assertGreaterEqual(result["summary"]["warnings"], 3)

    def test_parse_strict_cli_exit_codes(self) -> None:
        broken = run_cli("parse", str(EXAMPLES_DIR / "BrokenCounter.tla"), "--strict")
        self.assertEqual(broken.returncode, 1)
        payload = json.loads(broken.stdout)
        self.assertEqual(payload["module"], "BrokenCounter")
        self.assertGreater(payload["summary"]["errors"], 0)

        clean = run_cli("parse", str(EXAMPLES_DIR / "TicketMutex.tla"), "--strict")
        self.assertEqual(clean.returncode, 0)
        clean_payload = json.loads(clean.stdout)
        self.assertEqual(clean_payload["summary"]["errors"], 0)

        missing = run_cli("parse", str(EXAMPLES_DIR / "DoesNotExist.tla"))
        self.assertEqual(missing.returncode, 2)
        self.assertIn("not found", missing.stderr.lower())

    def test_parse_advanced_static_pitfalls(self) -> None:
        bad_spec = """
VARIABLES x, y, deadVar

Init == x' = 0 /\\ y = 0

TypeOK == x' >= 0 /\\ y \\in Nat

Step ==
    /\\ x = 0
    /\\ x' = 1
    /\\ x' = 2
    /\\ ghost' = 3
    /\\ UNCHANGED y

Next == Step

Spec == Init /\\ []Next
"""
        result = tla_helper.parse_tla_source(bad_spec, "BadSpec.tla")
        codes = {item["code"] for item in result["lints"]}
        self.assertIn("MISSING_MODULE_HEADER", codes)
        self.assertIn("PRIMED_IN_INIT", codes)
        self.assertIn("PRIMED_IN_INVARIANT", codes)
        self.assertIn("UNDECLARED_PRIMED_VAR", codes)
        self.assertIn("UNUSED_VARIABLE", codes)
        self.assertIn("SPEC_MISSING_STUTTERING", codes)
        self.assertIn("DUPLICATE_PRIME_ASSIGNMENT", codes)

    def test_strip_comments_handles_nested_blocks_and_strings(self) -> None:
        raw = (
            '---- MODULE CommentTest ----\n'
            '\\* line comment with VARIABLES fake\n'
            '(* outer (* nested *) comment with x\' = 1 *)\n'
            'VARIABLES s\n'
            'TypeOK == s \\in {"(* not a comment *)", "ok"}\n'
            'Init == s = "ok"\n'
            'Next == s = "ok" /\\ s\' = "(* not a comment *)"\n'
            'Spec == Init /\\ [][Next]_<<s>>\n'
            '====\n'
        )
        result = tla_helper.parse_tla_source(raw, "CommentTest.tla")
        self.assertEqual(result["variables"], ["s"])
        self.assertEqual(result["summary"]["errors"], 0)

    def test_explain_tlc_invariant_violation_and_diffs(self) -> None:
        log_path = EXAMPLES_DIR / "tlc_invariant_violation.log"
        log_text = log_path.read_text(encoding="utf-8")
        result = tla_helper.explain_tlc_log(log_text, source_label=str(log_path))

        self.assertEqual(result["error_type"], "INVARIANT_VIOLATION")
        self.assertEqual(result["violated_property"], "Bounded")
        self.assertEqual(result["trace_length"], 4)
        self.assertEqual(result["trace"][-1]["action"], "Increment")
        self.assertEqual(
            result["trace"][-1]["changed"]["count"],
            {"before": "1", "after": "2"},
        )
        self.assertIn("flag", result["trace"][-1]["unchanged"])
        self.assertIn("Increment", result["diagnosis"]["root_cause"])

        # Verify CLI --stdin produces the same structured diagnosis
        proc = run_cli("explain-tlc", "--stdin", stdin_text=log_text)
        self.assertEqual(proc.returncode, 0)
        cli_json = json.loads(proc.stdout)
        self.assertEqual(cli_json["error_type"], "INVARIANT_VIOLATION")
        self.assertEqual(cli_json["trace_length"], 4)

    def test_explain_tlc_deadlock(self) -> None:
        deadlock_log = """TLC2 Version 2.18
Error: Deadlock reached.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ lock = "free"
/\\ holder = "none"

State 2: <Acquire line 15, col 5 of module Lock>
/\\ lock = "held"
/\\ holder = "p1"

2 states generated, 2 distinct states found, 0 states left on queue.
"""
        result = tla_helper.explain_tlc_log(deadlock_log, source_label="deadlock.log")
        self.assertEqual(result["error_type"], "DEADLOCK")
        self.assertEqual(result["trace_length"], 2)
        self.assertIn("deadlock", result["diagnosis"]["root_cause"].lower())
        self.assertGreaterEqual(len(result["diagnosis"]["fix_suggestions"]), 1)

    def test_explain_tlc_liveness_lasso_and_stuttering(self) -> None:
        lasso_log = """TLC2 Version 2.18
Error: Temporal properties were violated.
Error: The following behavior constitutes a counter-example:
State 1: <Initial predicate>
/\\ pc = "waiting"
/\\ turn = 1

State 2: <Spin line 20, col 5 of module SpinLock>
/\\ pc = "waiting"
/\\ turn = 2

Back to state 1: <Reset line 25, col 5 of module SpinLock>
"""
        lasso = tla_helper.explain_tlc_log(lasso_log, source_label="lasso.log")
        self.assertEqual(lasso["error_type"], "LIVENESS_VIOLATION")
        self.assertIsNotNone(lasso["lasso_loop"])
        self.assertFalse(lasso["lasso_loop"]["is_stuttering_lasso"])
        self.assertEqual(lasso["lasso_loop"]["cycle_start_state"], 1)

        stutter_log = """TLC2 Version 2.18
Error: Temporal properties were violated.
Error: The following behavior constitutes a counter-example:
State 1: <Initial predicate>
/\\ flag = FALSE

State 2: Stuttering
"""
        stutter = tla_helper.explain_tlc_log(stutter_log, source_label="stutter.log")
        self.assertEqual(stutter["error_type"], "LIVENESS_VIOLATION")
        self.assertIsNotNone(stutter["lasso_loop"])
        self.assertTrue(stutter["lasso_loop"]["is_stuttering_lasso"])
        self.assertIn("WF_", " ".join(stutter["diagnosis"]["fix_suggestions"]))

    def test_explain_tlc_success_and_multiline_state_values(self) -> None:
        ok_log = """TLC2 Version 2.18
Model checking completed. No error has been found.
128 states generated, 42 distinct states found, 0 states left on queue.
"""
        ok = tla_helper.explain_tlc_log(ok_log, source_label="ok.log")
        self.assertEqual(ok["error_type"], "SUCCESS")
        self.assertEqual(ok["metrics"]["distinct_states"], 42)

        multiline_log = """Error: Invariant Consistency is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ rmState = ( rm1 :> "working" @@
  rm2 :> "working" )
/\\ tmState = "init"

State 2: <Prepare line 10, col 5 of module TwoPhase>
/\\ rmState = ( rm1 :> "prepared" @@
  rm2 :> "working" )
/\\ tmState = "init"
"""
        parsed = tla_helper.explain_tlc_log(multiline_log, source_label="multi.log")
        self.assertEqual(parsed["error_type"], "INVARIANT_VIOLATION")
        self.assertIn("rmState", parsed["trace"][1]["changed"])
        self.assertIn("tmState", parsed["trace"][1]["unchanged"])

    def test_gen_cfg_modes_and_atomic_write(self) -> None:
        spec_path = EXAMPLES_DIR / "TicketMutex.tla"
        parsed = tla_helper.parse_tla_source(spec_path.read_text(encoding="utf-8"), str(spec_path))

        spec_mode = tla_helper.generate_cfg_and_templates(parsed, use_init_next=False)
        self.assertIn("SPECIFICATION Spec", spec_mode["cfg_content"])
        self.assertIn("TypeOK", spec_mode["cfg_content"])
        self.assertIn("MutualExclusion", spec_mode["cfg_content"])
        self.assertIn("EventualEntry", spec_mode["cfg_content"])
        self.assertIn("reachability_test", spec_mode["templates"])

        init_next_mode = tla_helper.generate_cfg_and_templates(parsed, use_init_next=True)
        self.assertIn("INIT Init", init_next_mode["cfg_content"])
        self.assertIn("NEXT Next", init_next_mode["cfg_content"])

        with tempfile.TemporaryDirectory() as tmp:
            out_cfg = Path(tmp) / "TicketMutex.cfg"
            proc = run_cli("gen-cfg", str(spec_path), "--output", str(out_cfg))
            self.assertEqual(proc.returncode, 0)
            self.assertTrue(out_cfg.is_file())
            written = out_cfg.read_text(encoding="utf-8")
            self.assertIn("SPECIFICATION Spec", written)

    def test_translate_all_seven_patterns_lint_clean(self) -> None:
        listing = tla_helper.translate_pattern("list")
        names = [p["pattern"] for p in listing["patterns"]]
        expected = {
            "mutex",
            "lock",
            "queue",
            "raft-election",
            "idempotent-retry",
            "2pc",
            "rate-limiter",
        }
        self.assertEqual(set(names), expected)

        for pattern_name in sorted(expected):
            with self.subTest(pattern=pattern_name):
                res = tla_helper.translate_pattern(pattern_name)
                self.assertIn(f"---- MODULE {res['module']} ----", res["tla"])
                self.assertIn("SPECIFICATION Spec", res["cfg"])
                parsed = tla_helper.parse_tla_source(res["tla"], f"{res['module']}.tla")
                self.assertEqual(
                    parsed["summary"]["errors"],
                    0,
                    f"Pattern {pattern_name} had lint errors: {parsed['lints']}",
                )
                self.assertEqual(
                    parsed["summary"]["warnings"],
                    0,
                    f"Pattern {pattern_name} had lint warnings: {parsed['lints']}",
                )

    def test_translate_module_override_and_output_dir_cli(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            proc = run_cli(
                "translate",
                "--pattern",
                "2pc",
                "--module",
                "Payment2PC",
                "--output-dir",
                tmp,
            )
            self.assertEqual(proc.returncode, 0)
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["module"], "Payment2PC")

            tla_file = Path(tmp) / "Payment2PC.tla"
            cfg_file = Path(tmp) / "Payment2PC.cfg"
            self.assertTrue(tla_file.is_file())
            self.assertTrue(cfg_file.is_file())
            self.assertIn("---- MODULE Payment2PC ----", tla_file.read_text(encoding="utf-8"))

            strict_check = run_cli("parse", str(tla_file), "--strict")
            self.assertEqual(strict_check.returncode, 0)

    def test_cli_human_raw_and_version_flags(self) -> None:
        ver = run_cli("--version")
        self.assertEqual(ver.returncode, 0)
        self.assertIn("tla_helper.py", ver.stdout)

        parse_h = run_cli("parse", str(EXAMPLES_DIR / "TicketMutex.tla"), "--human")
        self.assertEqual(parse_h.returncode, 0)
        self.assertIn("Zero static pitfalls detected", parse_h.stdout)

        cfg_raw = run_cli("gen-cfg", str(EXAMPLES_DIR / "TicketMutex.tla"), "--raw")
        self.assertEqual(cfg_raw.returncode, 0)
        self.assertTrue(cfg_raw.stdout.lstrip().startswith("\\* TLC Model Checker Configuration"))

        tr_raw = run_cli("translate", "--pattern", "raft-election", "--raw")
        self.assertEqual(tr_raw.returncode, 0)
        self.assertIn("---- MODULE RaftElection ----", tr_raw.stdout)

    def test_security_zero_network_or_subprocess_imports(self) -> None:
        tree = ast.parse(CLI_PATH.read_text(encoding="utf-8"))
        forbidden = {"subprocess", "socket", "urllib", "http", "requests", "ftplib", "smtplib"}
        found: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    root_mod = alias.name.split(".")[0]
                    if root_mod in forbidden:
                        found.add(root_mod)
            elif isinstance(node, ast.ImportFrom) and node.module:
                root_mod = node.module.split(".")[0]
                if root_mod in forbidden:
                    found.add(root_mod)
        self.assertEqual(found, set(), f"Forbidden imports detected: {found}")


if __name__ == "__main__":
    unittest.main()
