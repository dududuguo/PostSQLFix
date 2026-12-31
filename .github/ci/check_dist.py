"""Check the release contents before installing the wheel."""

import tarfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def verify():
    (wheel,) = (ROOT / "dist").glob("*.whl")
    (sdist,) = (ROOT / "dist").glob("*.tar.gz")
    package = ROOT / "src" / "postsqlfix"
    expected = {
        p.relative_to(ROOT / "src").as_posix(): p
        for p in package.rglob("*")
        if p.suffix in {".py", ".yaml"}
    }
    with zipfile.ZipFile(wheel) as archive:
        names = archive.namelist()
        runtime = {name for name in names if ".dist-info/" not in name}
        if len(names) != len(set(names)) or runtime != expected.keys():
            raise RuntimeError(f"Unexpected wheel contents: {runtime ^ expected.keys()}")
        for name, path in expected.items():
            if archive.read(name) != path.read_bytes():
                raise RuntimeError(f"Wheel differs from checkout: {name}")
    with tarfile.open(sdist) as archive:
        names = {p.name.partition("/")[2] for p in archive if p.isfile()}
        required = {"proofs/check.py", "proofs/check_sqlite.py", "proofs/layers.py"}
        required.update("src/" + name for name in expected)
        required.update(
            p.relative_to(ROOT).as_posix()
            for p in (ROOT / "tests").rglob("*")
            if p.suffix in {".py", ".tsv", ".yaml"}
        )
        required.update(
            p.relative_to(ROOT).as_posix()
            for p in (ROOT / "proofs").rglob("*")
            if ".lake" not in p.parts
            and (
                p.suffix == ".lean"
                or p.name in {"lean-toolchain", "lake-manifest.json", "lakefile.toml"}
            )
        )
        forbidden = {
            n
            for n in names
            if n.startswith(("experiments/", "output/", ".github/", "results/"))
            or n.endswith((".csv", ".db", ".sqlite", ".jsonl", ".pyc", ".olean"))
        }
        if required - names or forbidden:
            raise RuntimeError(
                f"Missing: {sorted(required - names)}, unexpected: {sorted(forbidden)}"
            )
    print(f"Verified {len(expected)} wheel files and {len(names)} source distribution files")


if __name__ == "__main__":
    verify()
