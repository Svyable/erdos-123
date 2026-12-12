#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
: "${SNUG_MATHLIB:?Set SNUG_MATHLIB to the prepared pinned Mathlib checkout}"
test "$(git -C "$SNUG_MATHLIB" rev-parse HEAD)" = 065356127b1dc0016f66b7283ce0ce2c4055aa55
root="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$SNUG_MATHLIB"
lake env lean -DwarningAsError=true "$root/research/SnugResidueBlocks.lean" | tee "$tmp/lean.log"
python3 - "$tmp/lean.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
rows=re.findall(r"depends on axioms: \[([^\]]+)\]",s)
assert len(rows)==13
assert all({a.strip() for a in r.split(",")} <= {"propext","Classical.choice","Quot.sound"} for r in rows)
print("13 named standard-only audits")
PY
cd "$root"
python3 research/snug-residue-blocks/replay.py
python3 -O research/snug-residue-blocks/replay.py
