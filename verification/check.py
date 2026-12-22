"""Verify the local release against the tracked sources. Standard library only."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys
from zipfile import ZipFile

from rebuild import ROOT, LEAN, project, require

CHECKS = [['replay.py']]
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def hashes(path):
    result = {}
    for row in path.read_text(encoding="utf-8").splitlines():
        h, sep, name = row.partition("  ")
        require(sep and re.fullmatch("[0-9a-f]{64}", h) and name and name not in result, row)
        require(not Path(name).is_absolute() and ".." not in Path(name).parts, name)
        result[name] = h
    return result


def source_files():
    for f in ROOT.rglob("*"):
        rel = f.relative_to(ROOT)
        if any(s in {".git", ".lake", "__pycache__", "build-logs"} for s in rel.parts):
            continue
        if f.is_file() and rel.as_posix() != "RELEASE_SHA256SUMS":
            yield rel.as_posix()


def pins(installed):
    require((LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0",
            "Lean version changed")
    m = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    deps = {pkg["name"]: pkg["rev"] for pkg in m["packages"]}
    require(len(deps) == 9 and deps["mathlib"] == MATHLIB, "Mathlib pin or dependency set changed")
    require(MATHLIB in (LEAN / "lakefile.lean").read_text(encoding="utf-8"), "Lake pin changed")
    for name, rev in deps.items():
        require(re.fullmatch("[0-9a-f]{40}", rev), f"Unpinned dependency: {name}")
        if installed:
            dep = LEAN / m["packagesDir"] / name
            actual = subprocess.check_output(["git", "-C", str(dep), "rev-parse", "HEAD"],
                                             text=True).strip()
            require(rev == actual, f"Unexpected revision of {name}")
    print(f"Pins verified for {len(deps)} dependencies.")


def sources(info, installed):
    expected = hashes(ROOT / "RELEASE_SHA256SUMS")
    found = set(source_files())
    require(found == set(expected), f"File list differs: {sorted(found ^ set(expected))}")
    for name, digest in expected.items():
        require(sha(ROOT / name) == digest, f"Changed file: {name}")
    pins(installed)
    modules, _, checks, audit = project()
    require(len(modules) == info["modules"] and sum(checks.values()) == info["axiom_reports"],
            "Unexpected number of modules or reports")
    require(len({k[0] for k in audit}) == info["audited_declarations"], "Audit size changed")
    for ref in info["entry_points"]:
        f = ROOT / ref["source"]
        line = f.read_text(encoding="utf-8").splitlines()[ref["line"] - 1]
        require(ref["name"].split(".")[-1] in line, f"Stale link: {ref['name']}")
        require(any(k[0] == ref["name"] for k in audit), f"Missing statement: {ref['name']}")
    print(f"PASS: {len(expected)} file fingerprints, {len(modules)} modules and "
          f"{audit.total()} reference axiom reports.")


def release(info, folder):
    expected = {a["asset"]: a["sha256"] for a in info["assets"]}
    require(expected == hashes(folder / "SHA256SUMS"), "Release digest list differs")
    for a in info["assets"]:
        path = folder / a["asset"]
        require(sha(path) == a["sha256"], f"Asset differs: {path.name}")
        if "repository_file" in a:
            require(path.read_bytes() == (ROOT / a["repository_file"]).read_bytes(), path.name)
            continue
        with ZipFile(path) as z:
            files = a["files"]
            require(sorted(files) == sorted(z.namelist()), f"Members differ: {path.name}")
            for name, rel in files.items():
                require(z.read(name) == (ROOT / rel).read_bytes(), f"Changed archive file: {name}")
    print(f"PASS: {len(expected)} release assets, including all archive members.")


def numerical_checks():
    folder = ROOT / "checks"
    for args in CHECKS:
        print(f"Running {args[0]}", flush=True)
        subprocess.run([sys.executable, "-I", "-B", "-S", *args], cwd=folder, check=True)
    if not CHECKS:
        print("No separate numerical checks in this release.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", action="store_true", help="Verify tracked inputs (default)")
    parser.add_argument("--installed", action="store_true", help="Also verify Lake package checkouts")
    parser.add_argument("--checks", action="store_true", help="Run the independent numerical checks")
    parser.add_argument("--assets", type=Path, help="Folder containing the named downloads and SHA256SUMS")
    args = parser.parse_args()
    info = json.loads((ROOT / "SOURCE_PROVENANCE.json").read_text(encoding="utf-8"))
    sources(info, args.installed)
    if args.assets:
        release(info, args.assets)
    if args.checks:
        numerical_checks()


if __name__ == "__main__":
    main()
