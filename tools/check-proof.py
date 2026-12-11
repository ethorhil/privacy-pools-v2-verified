#!/usr/bin/env python3
"""Build the proof and check what it rests on.

Usage: python3 tools/check-proof.py [--skip-build]

Checks, in order:
  1. sources  no `axiom` declarations and no kernel-check bypass in PP/ or statement/PPStatement/
  2. build    `lake build PP PPStatement` exits 0 and prints no "declaration uses `sorry`" warning
  3. axioms   `lake env lean PP/Axioms.lean` prints one result per `#print axioms` line, and every
              axiom named is listed in tools/allowed-axioms.txt
  4. firewall the statement package imports nothing from PP or Clean

Prints PASS or FAIL as the last line; the exit code is 0 for PASS.
Needs Lean through elan (the toolchain in lean-toolchain). Standard library only.
"""
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
AXIOM_DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*axiom\s", re.M)
BYPASS = re.compile(r"debug\.skipKernelTC|implemented_by|@\[extern")
PRINT_AXIOMS = re.compile(r"^\s*#print\s+axioms\s+(\S+)", re.M)
DEPENDS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
NONE = re.compile(r"'([^']+)' does not depend on any axioms")


def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def lean_files(*dirs):
    for d in dirs:
        yield from sorted((ROOT / d).rglob("*.lean"))


def run(cmd):
    env = dict(os.environ)
    env["PATH"] = str(pathlib.Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
    p = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def main():
    failures = []

    # 1. sources
    for f in lean_files("PP", "statement/PPStatement"):
        body = strip_comments(f.read_text())
        rel = f.relative_to(ROOT)
        if AXIOM_DECL.search(body):
            failures.append(f"sources: axiom declaration in {rel}")
        if BYPASS.search(body):
            failures.append(f"sources: kernel-check bypass in {rel}")
    print("sources:", "ok" if not failures else "FAIL")

    # 2. build
    if "--skip-build" not in sys.argv:
        code, out = run(["lake", "build", "PP", "PPStatement"])
        if code != 0:
            failures.append(f"build: lake build exited {code}")
        if "declaration uses `sorry`" in out or "declaration uses 'sorry'" in out:
            failures.append("build: a declaration uses sorry")
        print("build:", "ok" if code == 0 else f"FAIL (exit {code})")

    # 3. axioms
    allowed = {line.strip() for line in (ROOT / "tools/allowed-axioms.txt").read_text().splitlines()
               if line.strip() and not line.startswith("#")}
    expected = PRINT_AXIOMS.findall((ROOT / "PP/Axioms.lean").read_text())
    code, out = run(["lake", "env", "lean", "PP/Axioms.lean"])
    results = {name: [a.strip() for a in axs.split(",") if a.strip()]
               for name, axs in DEPENDS.findall(out)}
    results.update({name: [] for name in NONE.findall(out)})
    if code != 0:
        failures.append(f"axioms: lean exited {code}")
    missing = [n for n in expected if n not in results]
    if missing:
        failures.append(f"axioms: no result for {', '.join(missing)}")
    for name, axs in results.items():
        extra = [a for a in axs if a not in allowed]
        if extra:
            failures.append(f"axioms: {name} depends on {', '.join(extra)}")
    print(f"axioms: {len(results)} of {len(expected)} theorems checked,",
          "ok" if not any(f.startswith("axioms") for f in failures) else "FAIL")

    # 4. firewall
    bad = []
    for f in lean_files("statement/PPStatement"):
        for imp in re.findall(r"^import\s+(\S+)", f.read_text(), re.M):
            if imp.split(".")[0] in ("PP", "Clean"):
                bad.append(f"{f.relative_to(ROOT)} imports {imp}")
    failures += [f"firewall: {b}" for b in bad]
    print("firewall:", "ok" if not bad else "FAIL")

    for f in failures:
        print("  " + f)
    print("PASS" if not failures else "FAIL")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
