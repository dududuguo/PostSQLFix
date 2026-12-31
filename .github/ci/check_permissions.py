"""Run identical fixed edit contracts through first_denied and Structural.AST.compare."""

import json
import os
import re
import subprocess
from pathlib import Path

from postsqlfix.repair.structural_frame import first_denied


def cell(scope, column):
    return ((("cte", scope), ("column", None)), (column,))


def tree(cells):
    def entry(item):
        path, tokens = item
        parts = []
        for label, index in path:
            position = "none" if index is None else f"some {index}"
            parts.append(f"({json.dumps(label)}, {position})")
        return f"([{', '.join(parts)}], {json.dumps(tokens)})"

    return "[" + ", ".join(map(entry, cells)) + "]"


def check_exploration(env):
    # The general checker also accepts bounded searches. These models already
    # close at depth 21, so losing closure is a regression.
    report = (Path(env["PROOF_OBJECTS"]) / "explore-all.log").read_text(encoding="utf-8")
    required = {"compact", "binding", "empty", "infra", "retry", "swapped", "original", "snapshot"}
    closed = set(re.findall(r"^CLOSED (\S+) .*?frontier=0\b", report, re.M))
    if required - closed:
        raise RuntimeError(f"Missing closed models: {sorted(required - closed)}")
    plans = subprocess.run(
        ["lake", "env", "lean", "--run", "../ModelChecking/ModelMain.lean", "check", "plans", "64"],
        cwd="proofs/Kernel",
        env=env,
        text=True,
        capture_output=True,
        check=True,
    ).stdout
    print(plans, end="")
    if not re.search(r"^(?:CLOSED plans |BOUNDED plans depth=64 )", plans, re.M):
        raise RuntimeError("Incomplete plan exploration")


def main():
    before = [cell(0, "missing"), cell(1, "missing")]
    fixed = [cell(0, "amount"), before[1]]
    cases = [
        (before, True),
        (fixed, True),
        ([before[0], cell(1, "amount")], False),
        ([fixed[0], cell(1, "amount")], False),
        ([cell(0, "other"), before[1]], False),
        ([cell(1, "amount"), before[1]], False),
        (fixed[:1], False),
        ([*fixed, cell(2, "extra")], False),
    ]

    def allowed(index, old, new):
        return index == 0 and old[1] == ("missing",) and new[1] == ("amount",)

    checks = [
        "import ASTFrame",
        "open Structural.AST",
        'def grant (i : Nat) (a b : Cell) := i == 0 && a.2 == ["missing"] && b.2 == ["amount"]',
    ]
    for candidate, expected in cases:
        if (first_denied(before, candidate, allowed) is None) != expected:
            raise AssertionError(candidate)
        checks.append(
            f"#guard Structural.AST.compare {tree(before)} {tree(candidate)} grant == {str(expected).lower()}"
        )
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(
        [env["PROOF_OBJECTS"], str(Path("proofs/Acceptance/.lake/build/lib/lean").resolve())]
    )
    subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd="proofs/Kernel",
        env=env,
        input="\n".join(checks) + "\n",
        text=True,
        check=True,
    )
    print(f"{len(cases)} permission checks passed in both Lean and Python")
    check_exploration(env)


if __name__ == "__main__":
    main()
