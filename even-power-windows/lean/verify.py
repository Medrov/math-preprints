"""Build the companion, replay it, and audit the public declarations."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent
MODULE = "EvenPowerCover"
DECLARATIONS = ("evenPowerLocal", "coverTransfer", "classData", "squareWindow", "primeSquareWindows")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args):
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout, file=sys.stderr, end="")
        result.check_returncode()
    return result.stdout


def main():
    print(run("lake", "env", "lean", "--version").strip(), flush=True)
    run("lake", "build")
    run("lake", "env", "leanchecker", MODULE)
    print("Kernel replay passed:", MODULE, flush=True)

    names = [f"{MODULE}.{decl}" for decl in DECLARATIONS]
    with tempfile.TemporaryDirectory() as directory:
        audit = Path(directory) / "Audit.lean"
        audit.write_text(
            f"import {MODULE}\n" + "".join(f"#print axioms {name}\n" for name in names),
            encoding="utf-8",
        )
        report = run("lake", "env", "lean", "-DwarningAsError=true", str(audit))
    print(report, end="")
    for name in names:
        prefix = f"'{name}'"
        entries = [line for line in report.splitlines() if line.startswith(prefix + " ")]
        if len(entries) != 1:
            raise SystemExit(f"Missing or ambiguous audit for {name}")
        if entries[0] == prefix + " does not depend on any axioms":
            continue
        match = re.fullmatch(re.escape(prefix) + r" depends on axioms: \[([^\]]+)\]", entries[0])
        if not match or not set(match[1].split(", ")).issubset(ALLOWED):
            raise SystemExit(f"Unexpected axiom audit: {entries[0]}")
    print(f"Verified {len(names)} public declarations.")


if __name__ == "__main__":
    main()
