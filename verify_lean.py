"""Rebuild the Lean modules from source in a clean directory. No downloads.

Use python verify_lean.py --mathlib PATH_TO_BUILT_MATHLIB
The executable 'lean' should be provided by elan with the pinned toolchain installed.
"""
from pathlib import Path
import argparse
from datetime import datetime, timezone
import hashlib
import os
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.19.0"
MODULES = ["Covariance", "Scalar", "Boundary", "AllSteps", "Coefficients",
           "Transfer", "Stars", "Induction"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LEAN = ["lean", "+"+TOOLCHAIN]


def run(cmd, cwd, env):
    out = subprocess.run(cmd, cwd=cwd, env=env, encoding="utf8",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if out.returncode:
        raise RuntimeError(out.stdout)
    return out.stdout.strip()


def check(mathlib):
    if (mathlib / "lean-toolchain").read_text(encoding="utf8").strip() != TOOLCHAIN:
        raise ValueError("The mathlib checkout must use " + TOOLCHAIN)
    libs = [mathlib/".lake"/"build"/"lib"/"lean"]
    if not (libs[0]/"Mathlib"/"Tactic"/"Ring.olean").is_file():
        raise FileNotFoundError("Build mathlib or install its matching cache first")
    for dep in sorted((mathlib/".lake"/"packages").iterdir()):
        sub = dep/".lake"/"build"/"lib"/"lean"
        if sub.is_dir():
            libs.append(sub)
    stamp = lambda: datetime.now(timezone.utc).isoformat(timespec="seconds")
    lines = ["Clean build started " + stamp()]
    with tempfile.TemporaryDirectory(prefix="dyck-lean-") as temp:
        dest = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [dest]+libs)))
        lines.append(run(LEAN+["--version"],dest,env))
        lines.append("Toolchain " + TOOLCHAIN)
        for cfg in ["lake-manifest.json","lean-toolchain"]:
            lines.append("mathlib "+cfg+" SHA256 "+hashlib.sha256((mathlib/cfg).read_bytes()).hexdigest())
        count = 0
        for name in MODULES:
            fn = name+".lean"
            shutil.copyfile(ROOT/fn, dest/fn)
            data = (dest/fn).read_bytes()
            src = data.decode("utf8")
            reports = re.findall(r"^#print axioms (\S+)", src, re.M)
            if not reports or re.search(r"\b(sorry|admit|axiom|native_decide)\b",src):
                raise RuntimeError("Check declarations in "+fn)
            out = run(LEAN+["-DwarningAsError=true", "-o", name+".olean", fn],dest,env)
            records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out)
            namespace = "DyckCovariance" if name == "Covariance" else "DyckStep"
            if [n for n, _ in records] != [namespace+"."+q for q in reports]:
                raise RuntimeError("Missing axiom output\n"+out)
            if any(set(a.split(", ")) - ALLOWED for _,a in records):
                raise RuntimeError("Unapproved dependency\n"+out)
            lines += ["", fn+" SHA256 "+hashlib.sha256(data).hexdigest(), out]
            print(fn, len(records), "axiom reports OK", flush=True)
            count += len(records)
        if "DyckStep.conditionalInduction" not in out:
            raise RuntimeError("Final theorem not reported")
    lines.extend(["", "Clean build finished "+stamp(),
                  f"{len(MODULES)} modules and {count} axiom reports passed.",
                  "Scope: conditional induction for abstract moments, with Inputs required.",
                  "No unconditional theorem for the concrete Dyck graph is asserted here."])
    (ROOT/"LEAN-REPORT.txt").write_text("\n".join(lines)+"\n",encoding="utf8")
    print("\n".join(lines[-4:]))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mathlib",type=Path,default=os.getenv("MATHLIB_DIR"))
    args = cli.parse_args()
    if args.mathlib is None:
        cli.error("Specify --mathlib or MATHLIB_DIR")
    check(args.mathlib.resolve())

