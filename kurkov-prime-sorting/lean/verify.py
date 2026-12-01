"""Build the pinned Lean project and audit the manuscript declarations."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = {
    "KurkovProof.lean": "149d7b78264307b5aae3c96a608b135f148e56e2",
    "OMAStatements/S_oeis_a073818.lean": "a72d64e567f7b029801b80a20194b7b068367429",
}
AUDITED = (
    "OMA.solution",
    "KurkovAudit.paper_theorem",
    "KurkovAudit.stabilized",
    "KurkovAudit.valid_block_index",
    "KurkovAudit.endpoint_rank",
    "KurkovAudit.exception_values",
    "KurkovAudit.strict_record",
)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def run(args, capture=False):
    return subprocess.run(
        args, cwd=ROOT, check=True, text=True, encoding="utf-8",
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT if capture else None,
    ).stdout


def main():
    for name, blob in SOURCES.items():
        data = (ROOT / name).read_bytes()
        header = f"blob {len(data)}\0".encode("ascii")
        if hashlib.sha1(header + data).hexdigest() != blob:
            raise SystemExit(f"Source differs from the upstream Git blob: {name}")
    print(run(["lake", "env", "lean", "--version"], capture=True).strip(), flush=True)
    run(["lake", "build"])
    for module in ("KurkovProof", "StatementAudit"):
        run(["lake", "env", "leanchecker", module])
        print(f"Kernel replay passed: {module}", flush=True)

    # Reimport the built modules so the audit sees the same environment as a reader.
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "AuditPublic.lean"
        commands = ["import StatementAudit", *("#print axioms " + n for n in AUDITED)]
        source.write_text("\n".join(commands) + "\n", encoding="utf-8")
        output = run(["lake", "env", "lean", os.fspath(source)], capture=True)
    print(output, end="")
    results = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output))
    for name in AUDITED:
        axioms = {s.strip() for s in results.get(name, "").split(",")}
        if axioms != STANDARD:
            raise SystemExit(f"Unexpected axiom audit for {name}: {sorted(axioms)}")
    print(f"PASS: submitted proof, statement audit, {len(AUDITED)} transitive axiom checks.")


if __name__ == "__main__":
    main()
