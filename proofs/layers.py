"""Compile the additional layers with the kernel's locked Lake environment."""

import argparse
import concurrent.futures as futures
import graphlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LAYERS = (
    "Representation",
    "PropertyDerivation",
    "OperatorContracts",
    "PlanSynthesis",
    "Search",
    "Reachability",
    "Dialects",
    "Engineering",
    "ModelChecking",
    "Integration",
)
AGGREGATES = {
    "Solution": "Bridge.Solution.all",
    "Submission": "Suite.Solution.all",
    "EvidenceAnswer": "Evidence.Solution.all",
    "SearchAnswer": "FrontierLab.Solution.all",
    "FidelityAnswer": "Fidelity.Solution.all",
    "PostSQLFixGuarantees": "PostSQLFix.guarantees",
}


def sources(base):
    for directory, subdirs, names in base.walk():
        subdirs[:] = sorted(d for d in subdirs if d != ".lake")
        for filename in sorted(names):
            if filename.endswith(".lean"):
                yield directory / filename


def inventory():
    files = {}
    for layer in LAYERS:
        base = ROOT / layer
        for path in sources(base):
            name = ".".join(path.relative_to(base).with_suffix("").parts)
            if name in files:
                raise ValueError(f"Duplicate module {name}")
            files[name] = (base, path)
    if len(files) != 300:
        raise ValueError(f"Expected 300 additional modules, found {len(files)}")
    return files


def run(command, env, log, stdin=None):
    result = subprocess.run(
        command,
        input=stdin,
        cwd=ROOT / "Kernel",
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
    )
    log.write_text(result.stdout, encoding="utf-8", newline="\n")
    if result.returncode:
        raise RuntimeError(f"{log.name}\n{result.stdout[-2200:]}")
    return result.stdout


def build(out, jobs):
    files = inventory()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(
        [str(out), str(ROOT / "Acceptance/.lake/build/lib/lean"), env.get("LEAN_PATH", "")]
    )
    deps = graphlib.TopologicalSorter()
    for name, (_, path) in files.items():
        text = path.read_text(encoding="utf-8")
        imports = re.findall(r"^import\s+([\w.]+)", text, re.MULTILINE)
        deps.add(name, *(dep for dep in imports if dep in files))
    deps.prepare()

    def compile_one(name):
        base, path = files[name]
        obj = out.joinpath(*name.split(".")).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        flags = ["-DautoImplicit=false"] if name.startswith("MySQL.") or name == "MySQL" else []
        run(["lean", *flags, "-R", base, "-o", obj, path], env, out / (name + ".log"))

    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        count = 0
        while deps.is_active():
            for name in deps.get_ready():
                running[pool.submit(compile_one, name)] = name
            finished, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for task in finished:
                name = running.pop(task)
                task.result()
                deps.done(name)
                count += 1
                if count % 20 == 0 or count == len(files):
                    print(f"Built {count}/{len(files)} modules", flush=True)
    return env


AUDIT = r"""
open Lean
run_cmd do
  let env ← getEnv
  let targets : List String := MODULE_NAMES
  let mut total := 0
  let mut allNames := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if targets.contains mod.toString then
      total := total + 1
      for decl in data.constants do
        match decl with
        | .thmInfo th => allNames := allNames.push th.name
        | .axiomInfo ax => throwError m!"Unexpected local axiom {ax.name}"
        | _ => pure ()
  unless total == targets.length do throwError m!"Missing modules {total}/{targets.length}"
  let (_, st) := ((allNames.forM CollectAxioms.collect).run env).run {}
  for ax in st.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"Unapproved dependency {ax}"
  logInfo m!"AUDITED {total} {allNames.size} {st.axioms}"
"""


def audit(out, env, jobs):
    """Check every theorem constant, including private helper declarations."""
    modules = inventory()
    for layer in ("Kernel", "Acceptance"):
        base = ROOT / layer
        for path in sources(base):
            rel = path.relative_to(base)
            name = ".".join(rel.with_suffix("").parts)
            if name in modules:
                raise ValueError(f"Duplicate module {name}")
            modules[name] = (base, path)
    if len(modules) != 428:
        raise ValueError("Unexpected source count")
    groups = {}
    for name, (base, path) in modules.items():
        data = path.read_bytes()
        if data.startswith(b"\xef\xbb\xbf") or b"\r" in data or not data.endswith(b"\n"):
            raise ValueError(f"Expected UTF-8 without BOM and LF endings in {path}")
        text = data.decode("utf-8")
        # Independent executables each define a global main.
        group = "exe-" + name if re.search(r"^def main\b", text, re.M) else base.name
        groups.setdefault(group, []).append(name)

    def check_group(item):
        label, names = item
        code = ["import Lean"] + ["import " + name for name in names]
        for module, target in AGGREGATES.items():
            if module in names:
                code.extend([f"#check {target}", f"#print axioms {target}"])
        if "PostSQLFixGuarantees" in names:
            code.append("example : PostSQLFixGuarantees := PostSQLFix.guarantees")
            for dialect in ("sqlite", "mysql"):
                target = f"PostSQLFix.guarantees.{dialect}"
                code.append(
                    f"example : Guarantees.System .{dialect} DialectAcceptance.{dialect} := {target}"
                )
                for field in ("general", "trees", "reports", "edits", "exact", "publish", "frame"):
                    code.append(f"#check {target}.{field}")
        if "DialectAcceptance" in names:
            for dialect in ("sqlite", "mysql"):
                target = f"DialectAcceptance.{dialect}_accept"
                code.extend([f"#check {target}", f"#print axioms {target}"])
        code.append(AUDIT.replace("MODULE_NAMES", json.dumps(names)))
        report = run(
            ["lean", "--stdin"], env, out / ("audit-" + label + ".log"), "\n".join(code) + "\n"
        )
        match = re.search(r"^AUDITED (\d+) (\d+) ", report, re.M)
        if not match or int(match[1]) != len(names):
            raise ValueError(f"Incomplete audit in {label}")
        return int(match[2])

    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        count = sum(pool.map(check_group, groups.items()))
    print(
        f"Audited {len(modules)} modules and {count} theorem constants including generated helpers"
    )


def explore(out, env):
    for model, depth in [("all", "21"), ("mutations", "6")]:
        report = run(
            ["lean", "--run", ROOT / "ModelChecking/ModelMain.lean", "check", model, depth],
            env,
            out / ("explore-" + model + ".log"),
        )
        if model == "all":
            if len(re.findall(r"^(?:CLOSED|BOUNDED) ", report, re.M)) != 9:
                raise ValueError("Incomplete state exploration")
            print(report)
        else:
            failures = re.findall(r"^MUTATION FAIL (\S+) depth=(\d+)", report, re.M)
            if (
                len(set(name for name, _ in failures)) != 8
                or "All mutations detected" not in report
            ):
                raise ValueError("Incomplete mutation checks")
            for name, depth in failures:
                print(f"Detected {name} at depth {depth} and replayed the counterexample")


def verify(out, jobs):
    env = build(out, jobs)
    audit(out, env, jobs)
    explore(out, env)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--output", type=Path, help="Keep objects and logs in a new directory")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.output:
        out = args.output.resolve()
        out.mkdir(parents=True, exist_ok=False)
        verify(out, args.jobs)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp), args.jobs)


if __name__ == "__main__":
    main()
