"""Replay every proof in dependency order. Run through 'lake env' inside lean/."""
from collections import Counter
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LOG = ROOT / "build-logs"
REPORT = ROOT / "verification" / "lean-audit.txt"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def reports(s):
    matches = re.findall(
        r"^'([^\n]+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        s, re.M)
    result = Counter()
    for name, deps in matches:
        axioms = frozenset(deps.replace(",", " ").split())
        require(axioms <= STANDARD, f"Unexpected axiom for {name}: {sorted(axioms - STANDARD)}")
        result[name, tuple(sorted(axioms))] += 1
    return result


def project():
    paths = [f.relative_to(LEAN) for f in LEAN.rglob("*.lean")
             if ".lake" not in f.relative_to(LEAN).parts and f.name != "lakefile.lean"]
    modules = {".".join(f.with_suffix("").parts): f for f in sorted(paths)}
    imports = {}
    checks = {}
    for name, rel in modules.items():
        content = (LEAN / rel).read_text(encoding="utf-8")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", content, flags=re.S)
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by)\b",
                              code), f"Review trusted code or placeholder in {rel}")
        deps = re.findall(r"^import +(\S+)", code, re.M)
        for dep in deps:
            require(dep in modules or dep.split(".")[0] in ("Mathlib", "Lean", "Lake", "Init"),
                    f"{name} imports missing module {dep}")
        imports[name] = [d for d in deps if d in modules]
        checks[name] = len(re.findall(r"^#print axioms +", code, re.M))
    order = list(TopologicalSorter(imports).static_order())
    require("Proofs" in modules and sum(checks.values()) > 0, "Missing Proofs.lean or axiom checks")
    audit = reports(REPORT.read_text(encoding="utf-8"))
    require(audit.total() == sum(checks.values()), "Audit count and source disagree")
    return modules, order, checks, audit


def main():
    modules, order, checks, expected = project()
    version = subprocess.check_output(["lean", "--version"], cwd=LEAN).decode().strip()
    require("version 4.19.0," in version and "6caaee842e94" in version, version)
    print(version, flush=True)
    LOG.mkdir(exist_ok=True)
    actual = Counter()
    with tempfile.TemporaryDirectory(prefix="proof-", dir=LOG) as tmp:
        # Exclude the project's build tree. Only fresh local imports are used.
        deps = []
        for name in os.environ.get("LEAN_PATH", "").split(os.pathsep):
            if not name:
                continue
            path = (LEAN / name).resolve()
            if path != LEAN and not path.is_relative_to(LEAN / ".lake" / "build"):
                deps.append(str(path))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + deps))
        env.setdefault("LEAN_NUM_THREADS", "2")
        for index, name in enumerate(["lakefile"] + order):
            rel = Path("lakefile.lean") if index == 0 else modules[name]
            print(f"[{index}/{len(order)}] {rel.as_posix()}", flush=True)
            dest = Path(tmp) / rel.with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            result = subprocess.run(["lean", "-s65536", "-o", str(dest), str(rel)],
                                    env=env, cwd=LEAN, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            text = result.stdout.decode("utf-8").replace("\r", "")
            (LOG / (name + ".txt")).write_bytes(text.encode())
            if result.returncode or any(s in text for s in ("error:", "warning:", "sorryAx")):
                print(text[-2500:])
                raise RuntimeError(f"Build failed for {rel}. Inspect build-logs/{name}.txt")
            require(dest.is_file(), f"No object produced for {rel}")
            got = reports(text)
            require(got.total() == checks.get(name, 0), f"Missing axiom output in {rel}")
            actual.update(got)
    require(actual == expected, f"Audit mismatch. Missing {expected - actual}, new {actual - expected}")
    print(f"PASS: {len(order)} modules, {actual.total()} axiom reports for "
          f"{len(set(k[0] for k in actual))} distinct declarations.")


if __name__ == "__main__":
    main()
