"""Build and audit the complete Post-SQLFix Lean development."""

import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(folder, imports, targets):
    project = ROOT / folder
    subprocess.run(["lake", "build"], cwd=project, check=True)
    if folder == "Kernel":
        subprocess.run(["lake", "test"], cwd=project, check=True)
    lines = [f"import {name}" for name in imports]
    for name in targets:
        lines.extend([f"#check {name}", f"#print axioms {name}"])
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=project,
        input="\n".join(lines) + "\n",
        capture_output=True,
        encoding="utf-8",
    )
    print(result.stdout, result.stderr)
    result.check_returncode()
    for name in targets:
        pattern = rf"'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        match = re.search(pattern, result.stdout)
        if not match:
            raise ValueError(f"Missing axiom report for {name}")
        if match[1] and set(map(str.strip, match[1].split(","))) - ALLOWED:
            raise ValueError(f"Unexpected axiom for {name}")
    print(f"Checked {len(targets)} declarations in {folder}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4, help="parallel Lean processes")
    parser.add_argument(
        "--output", type=Path, help="keep extra objects and logs in a new directory"
    )
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    source = (ROOT / "Kernel/Proofs.lean").read_text(encoding="utf-8")
    names = re.findall(r"^theorem (\w+)", source, re.MULTILINE)
    if len(set(names)) != 26:
        raise ValueError("Unexpected kernel target list")
    check("Kernel", ["Proofs"], ["PostSQLFix.Proofs.Final." + name for name in names])
    check(
        "Acceptance",
        ["AdapterAnswer", "IdentityAnswer", "Answer"],
        ["Adapter.Solution.all", "P0.Solution.all", "AbstractAC.Solution.all"],
    )
    command = ["lake", "env", sys.executable, "-B", ROOT / "layers.py", "--jobs", str(args.jobs)]
    if args.output:
        command.extend(["--output", args.output.resolve()])
    subprocess.run(command, cwd=ROOT / "Kernel", check=True)
