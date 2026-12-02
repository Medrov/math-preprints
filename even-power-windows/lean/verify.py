"""Build the companion, replay it, and audit the public declarations."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent
DECLARATIONS = {
    "CorollaryAffineRoots": ("EvenPowerCover.AffineRoots", (
        "primeRoots",
        "primeRootCount",
        "intProduct_dvd_iff_root",
        "squarefreeRootCount_eq_prod",
        "squarefreeRootCount",
    )),
    "CorollaryAlgebra": ("EvenPowerCover", (
        "irreducibleBinomialOfModFour",
        "binomialOfFiniteCover",
    )),
    "CorollaryAverage": ("EvenPowerCover.PhaseAverage", (
        "mem_missedPhases",
        "oneLabelFraction",
        "mem_missedLabels",
        "meanMissedLabels",
        "existsFewMissedLabels",
        "divisorMissProduct",
        "existsFewMissedAwayFromDivisors",
    )),
    "CorollaryCover": ("EvenPowerCover", (
        "atMostOneReserveDivisor",
        "assignReservePrimes",
        "completeAdditiveCover",
    )),
    "CorollaryLogWindow": ("EvenPowerWindows", (
        "primorialCoefficientWindow",
        "log_primorialCoefficient_le",
        "exists_logarithmicWindow",
    )),
    "CorollaryPowerImage": ("EvenPowerCover.PowerImage", (
        "mem_phases",
        "card_phases",
        "phaseTypeHitWeight",
        "bothTargets",
        "oneTargetFraction",
        "bothHitFractions",
        "noHitAtDivisor",
    )),
    "CorollaryRankin": ("EvenPowerCover.Rankin", (
        "smoothEulerSum",
        "smoothCount_le_product",
        "primeWeight_le",
        "cutoffPower_le",
        "eulerProductAboveOne_le",
        "rankinEulerProduct_le",
        "smoothCount_logSaving",
        "smoothNeighbors_le_twice",
        "smoothNeighbors_logSaving",
        "smoothNeighbors_at_cutoff",
    )),
    "CorollaryReduction": ("EvenPowerWindows", (
        "corollaryTwo_of_finiteCoverBound",
        "finiteCoverBound_of_reserve",
        "corollaryTwo_of_reserve",
    )),
    "CorollaryScale": ("EvenPowerWindows", (
        "windowScale_le_of_comparable",
    )),
    "CorollarySieve": ("EvenPowerSieve", (
        "subsetWeightSum",
        "subsetWeightMoment",
        "subsetWeightTruncation",
        "primeLogSumLe",
        "twoRootSelbergTruncation",
        "gcdWeightedSumByDivisors",
        "gcdWeightedSumLowerBound",
    )),
    "CorollarySquareProduct": ("EvenPowerWindows", (
        "harmonic_le_finiteEulerProduct",
        "finiteEulerProduct_le_inv_log",
        "squareMissFactor_le",
        "squareMissProduct_le",
        "squareMissProduct_paperCutoff_le",
        "squareGcdMissProduct_le",
    )),
    "EvenPowerCover": ("EvenPowerCover", (
        "evenPowerLocal",
        "coverTransfer",
        "classData",
        "squareWindow",
        "primeSquareWindows",
    )),
}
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
    modules = list(DECLARATIONS)
    # Replaying two modules at a time keeps the number of Mathlib environments bounded.
    for index in range(0, len(modules), 2):
        batch = modules[index:index + 2]
        run("lake", "env", "leanchecker", *batch)
        for module in batch:
            print("Kernel replay passed:", module, flush=True)

    names = [f"{namespace}.{decl}" for namespace, declarations in DECLARATIONS.values()
             for decl in declarations]
    with tempfile.TemporaryDirectory() as directory:
        audit = Path(directory) / "Audit.lean"
        audit.write_text(
            "".join(f"import {module}\n" for module in modules) + "".join(f"#print axioms {name}\n" for name in names),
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
