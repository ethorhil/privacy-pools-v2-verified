#!/usr/bin/env python3
"""Check that the copy in this repository is the file the comparison in match/ used.

Usage: python3 tools/check-export.py [circuit ...]
       circuits: deposit, ragequit, transact_NxM; default: deposit ragequit transact_1x1

For each circuit: export the copy to .r1cs with CLean's Circom backend (PP/Export/), and compare
the first 16 hex digits of its sha256 with the `copy` entry of
match/results/final-match/<circuit>/header.txt. Also rebuilds the per-size table from the logs in
match/results/final-match/ and compares it with TABLE.md.

Needs the built proof (`lake build`). Downloads nothing. Output goes to build-artifacts/, which is
not tracked. Prints PASS or FAIL as the last line; the exit code is 0 for PASS.
"""
import hashlib
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def run(cmd):
    env = dict(os.environ)
    env["PATH"] = str(pathlib.Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
    p = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def main():
    circuits = sys.argv[1:] or ["deposit", "ragequit", "transact_1x1"]
    ok = True
    for c in circuits:
        out = f"build-artifacts/check-export/{c}"
        m = re.fullmatch(r"transact_([1-5])x([1-5])", c)
        if m:
            cmd = ["lake", "env", "lean", "--run", "PP/Export/Transact.lean", m.group(1), m.group(2), out]
        elif c in ("deposit", "ragequit"):
            cmd = ["lake", "env", "lean", "--run", f"PP/Export/{c.capitalize()}.lean", out]
        else:
            print(f"{c}: unknown circuit")
            ok = False
            continue
        code, text = run(cmd)
        f = ROOT / out / f"{c}.r1cs"
        if code != 0 or not f.exists():
            print(f"{c}: export failed (exit {code})\n{text[-2000:]}")
            ok = False
            continue
        got = hashlib.sha256(f.read_bytes()).hexdigest()[:16]
        header = (ROOT / "match/results/final-match" / c / "header.txt").read_text()
        want = re.search(r"copy ([0-9a-f]{16})", header).group(1)
        print(f"{c}: exported .r1cs sha256 {got}, comparison used {want}: {'same' if got == want else 'DIFFERENT'}")
        ok = ok and got == want

    code, table = run([sys.executable, "-I", "tools/match-names-collect.py", "match/results/final-match"])
    same = code == 0 and table == (ROOT / "match/results/final-match/TABLE.md").read_text()
    print("table rebuilt from the logs equals match/results/final-match/TABLE.md:", "yes" if same else "NO")
    ok = ok and same

    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
