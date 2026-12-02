"""Build the Lean package, audit its public theorems, and replay its proof modules."""

import json
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent
UPSTREAM_ROOT = "ErdosStraus"
UPSTREAM_ENTRY = "ErdosStraus.Estimates.ReciprocalPrimes"
UPSTREAM_MODULE_COUNT = 52
FINAL_THEOREMS = {
    "EvenPowerWindows.reserveOutnumbersSurvivors",
    "EvenPowerWindows.corollaryTwo",
}

# Both examples require proofs with precisely the mathematical hypotheses in the paper.
FINAL_TYPES = """
example {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    EvenPowerWindows.ReserveOutnumbersSurvivors d :=
  EvenPowerWindows.reserveOutnumbersSurvivors hd he

example {d : ℕ} (hd : 2 ≤ d) (he : Even d) : EvenPowerWindows.CorollaryTwoAt d :=
  EvenPowerWindows.corollaryTwo hd he
"""

# Read the actual compiled environment. This also finds theorems whose source uses
# attributes, unicode names, nested namespaces, or the "lemma" spelling.
AUDIT = """
open Lean in
run_cmd do
  let ownModules : List String := @OWN_MODULES@
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if modName.getRoot.toString == "ErdosStraus" then
      IO.println s!"UPSTREAM {modName}"
    if ownModules.contains modName.toString then
      IO.println s!"MODULE {modName}"
      for ci in env.header.moduleData[i]!.constants do
        let name := ci.name
        if ci.isTheorem && !isPrivateName name && !name.isInternal then
          let axioms ← collectAxioms name
          unless axioms.all allowed.contains do
            throwError "Unexpected axioms for {name}: {axioms}"
          IO.println s!"THEOREM {name} {axioms}"
"""


def capture(*args):
    completed = subprocess.run(
        args, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    if completed.returncode:
        raise SystemExit(f"{' '.join(args)} failed ({completed.returncode})\n{completed.stdout}")
    return completed.stdout


def audit(modules):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Audit.lean"
        imports = "".join(f"import {module}\n" for module in modules)
        path.write_text(
            "import Lean\n" + imports + FINAL_TYPES
            + AUDIT.replace("@OWN_MODULES@", json.dumps(modules)),
            encoding="utf-8",
        )
        report = capture("lake", "env", "lean", "-DwarningAsError=true", str(path))
    lines = report.splitlines()
    seen = {line.removeprefix("MODULE ") for line in lines if line.startswith("MODULE ")}
    if seen != set(modules):
        raise SystemExit(f"Companion module inventory differs: {sorted(seen ^ set(modules))}")
    upstream = sorted({line.removeprefix("UPSTREAM ") for line in lines if line.startswith("UPSTREAM ")})
    if UPSTREAM_ENTRY not in upstream or len(upstream) != UPSTREAM_MODULE_COUNT:
        raise SystemExit(f"Unexpected {UPSTREAM_ROOT} import closure ({len(upstream)}): {upstream}")
    theorems = [line for line in lines if line.startswith("THEOREM ")]
    names = {line.split()[1] for line in theorems}
    if not FINAL_THEOREMS <= names:
        raise SystemExit(f"Missing theorem declarations: {sorted(FINAL_THEOREMS - names)}")
    for theorem in sorted(theorems):
        print(theorem, flush=True)
    return upstream, len(names)


def replay(modules):
    # leanchecker runs all requested modules concurrently. Batches of two bound memory use.
    for index in range(0, len(modules), 2):
        batch = modules[index:index + 2]
        report = capture("lake", "env", "leanchecker", "--verbose", *batch)
        checked = {line.removeprefix("replaying ") for line in report.splitlines()
                   if line.startswith("replaying ")}
        if missing := set(batch) - checked:
            raise SystemExit(f"Kernel replay omitted {sorted(missing)}")
        for module in batch:
            print(f"Kernel replay passed: {module}", flush=True)


def main():
    modules = sorted(path.stem for path in ROOT.glob("*.lean"))
    if "CorollaryTwo" not in modules:
        raise SystemExit("Missing the source for the final CorollaryTwo module")
    print(capture("lake", "env", "lean", "--version").strip(), flush=True)
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    upstream, count = audit(modules)
    replay(upstream + modules)
    print(f"Verified {count} public companion theorems; replayed {len(modules)} companion "
          f"modules and {len(upstream)} {UPSTREAM_ROOT} modules.")


if __name__ == "__main__":
    main()
