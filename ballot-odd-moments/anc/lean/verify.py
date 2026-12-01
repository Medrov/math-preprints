"""Rebuild and kernel-replay the formalization of Theorem 1.1 from source."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
MODULES = (
    "BallotBase", "Ternary", "Ratio", "RowMoments", "Multiple", "UnitShell",
    "ShellSum", "PowerExpansion", "Normalize", "BallotOddMoments",
)
THEOREMS = {
    "paper_theorem", "single_step", "tower", "at_three", "normalized_rat",
}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(command, env=None, capture=False):
    result = subprocess.run(
        command, cwd=ROOT, env=env, check=True, text=True, encoding="utf-8",
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT if capture else None,
    )
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages",
                        help="directory of prebuilt, pinned Lake packages")
    args = parser.parse_args()
    packages = args.packages.resolve()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    libraries = []
    for package in manifest["packages"]:
        checkout = (packages / package["name"]).resolve()
        revision = run(["git", "-C", str(checkout), "rev-parse", "HEAD"], capture=True).strip()
        if revision != package["rev"]:
            raise SystemExit(f"Unexpected revision for {package['name']}: {revision}")
        if package["name"] == "mathlib":
            print(f"mathlib {revision}", flush=True)
        lib = checkout / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            libraries.append(str(lib))
    if not (packages / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean").is_file():
        raise SystemExit("Build the mathlib cache first with 'lake exe cache get'.")
    print(run(["lean", "+" + toolchain, "--version"], capture=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="ballot-lean-") as temp:
        build = Path(temp)
        env = os.environ.copy()
        env.update(LEAN_PATH=os.pathsep.join([str(build), *libraries]),
                   LEAN_NUM_THREADS="1")
        for module in MODULES:
            source = ROOT / f"{module}.lean"
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            print(f"Compile {source.name}  sha256 {digest}", flush=True)
            run(["lean", "+" + toolchain, "-j", "2", "-o", str(build / f"{module}.olean"),
                 source.name], env)
        for module in MODULES:
            print(f"Kernel replay {module}", flush=True)
            run(["leanchecker", "+" + toolchain, module], env)
        print("Transitive axiom audit and the sharp example at 3", flush=True)
        audit = run(["lean", "+" + toolchain, "-j", "2", "Audit.lean"], env, capture=True)
        print(audit, end="", flush=True)
        found = set()
        for name, axioms in re.findall(r"'BallotOdd\.(\w+)' depends on axioms: \[([^\]]*)\]", audit):
            used = {item.strip() for item in axioms.split(",") if item.strip()}
            if used != STANDARD_AXIOMS:
                raise SystemExit(f"Unexpected axioms for {name}: {sorted(used)}")
            found.add(name)
        if found != THEOREMS:
            raise SystemExit(f"Incomplete audit: {sorted(found)}")
        print("PASS: all ten proof modules recompiled and kernel-replayed; axiom audit passed.",
              flush=True)


if __name__ == "__main__":
    main()
