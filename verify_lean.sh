#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean/erdos700"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

if grep -nEw 'sorry|admit|native_decide|axiom' -- *.lean; then
    echo 'Disallowed proof shortcut or axiom declaration' >&2
    exit 1
else
    test "$?" -eq 1
fi

lean --version
lake build
lake env leanchecker Savings Selection Moments Linear
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean Audit.lean | tee "$audit"
python3 - "$audit" <<'PY'
from pathlib import Path
import re
import sys

names = re.findall(r"^#print axioms (Erdos700\.\w+)$", Path("Audit.lean").read_text(), re.M)
if len(names) != 35 or len(set(names)) != 35:
    sys.exit("Expected 35 distinct declarations in Audit.lean")
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
if sorted(name for name, _ in reports) != sorted(names):
    sys.exit("Axiom reports do not match Audit.lean")
for name, axioms in reports:
    if set(a.strip() for a in axioms.split(",")) != allowed:
        sys.exit(f"Unexpected axiom set for {name}: {axioms}")
print("Verified all 35 axiom reports.")
PY
