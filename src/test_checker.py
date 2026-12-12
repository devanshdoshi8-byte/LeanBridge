"""Offline self-test for verify_lean_code (no LLM API key required)."""

from __future__ import annotations

import json
import sys
from pathlib import Path

try:
    from .lean_checker import verify_lean_code
except ImportError:
    from lean_checker import verify_lean_code

CASES = [
    (
        "valid_proof",
        """def double (n : Nat) : Nat :=
  n + n

theorem double_is_twice (n : Nat) : double n = 2 * n := by
  unfold double
  omega
""",
        lambda r: r["verified"] is True and r["exit_code"] == 0,
    ),
    (
        "sorry_proof",
        """def double (n : Nat) : Nat :=
  n + n

theorem double_is_twice (n : Nat) : double n = 2 * n := by
  sorry
""",
        lambda r: r["sorry_free"] is False and r["verified"] is False,
    ),
    (
        "buggy_proof",
        """def double (n : Nat) : Nat :=
  n + 1

theorem double_is_twice (n : Nat) : double n = 2 * n := by
  unfold double
  omega
""",
        lambda r: r["compiled"] is False and r["verified"] is False and r["exit_code"] != 0,
    ),
]


def main() -> int:
    all_passed = True
    for name, code, assertion in CASES:
        result = verify_lean_code(code)
        passed = assertion(result)
        all_passed = all_passed and passed
        print(f"=== CASE: {name} | PASS={passed} ===")
        print(json.dumps(result, indent=2))

    workspace = Path(__file__).resolve().parent.parent / "lean_workspace"
    leftovers = [p.name for p in workspace.glob("tmp_*.lean")]
    print(f"Leftover temp files in lean_workspace: {leftovers}")
    if leftovers:
        all_passed = False

    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
