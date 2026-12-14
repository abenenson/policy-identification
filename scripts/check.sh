#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

lake build --wfail
log=$(mktemp)
trap 'rm -f -- "$log"' EXIT
lake env lean -DautoImplicit=false -DwarningAsError=true Verify.lean | tee "$log"

python3 - "$log" <<'PY'
from pathlib import Path
import re
import sys

expected = re.findall(r"^#print axioms (\S+)$", Path("Verify.lean").read_text(), re.M)
records = re.findall(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    Path(sys.argv[1]).read_text(),
)
if not expected or [name for name, _ in records] != expected:
    sys.exit("Axiom audit did not report every declaration in Verify.lean in order.")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in records:
    unexpected = {ax.strip() for ax in axioms.split(",") if ax.strip()} - allowed
    if unexpected:
        sys.exit(f"{name} depends on unexpected axioms: {sorted(unexpected)}")
print(f"Axiom audit passed for {len(records)} declarations.")
PY

python3 scripts/check_pilot.py
python3 scripts/check_sampling.py
python3 scripts/check_substitutions.py
python3 scripts/check_designs.py
python3 -IB scripts/check_thresholds.py
python3 -IB scripts/test_readme.py
