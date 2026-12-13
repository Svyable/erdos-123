#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
: "${SNUG_MATHLIB:?Set pinned Mathlib checkout}"
test "$(git -C "$SNUG_MATHLIB" rev-parse HEAD)" = 065356127b1dc0016f66b7283ce0ce2c4055aa55
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$root/research/snug-switch/"*.lean "$d/"
cd "$SNUG_MATHLIB"
lake env lean --version | grep '4.35.0-rc2'
lake env bash -c '
set -euo pipefail
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in ModularSwitch SnugTransport; do
  if grep -En "\\b(sorry|admit|native_decide)\\b|^[[:space:]]*(axiom|constant)[[:space:]]" "$m.lean"; then exit 1; fi
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
done
' bash "$d"
python3 - "$d" <<'PY'
import pathlib,re,sys
p=pathlib.Path(sys.argv[1])
expected={'ModularSwitch':11,'SnugTransport':4}
for name,count in expected.items():
    reports=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",(p/(name+'.log')).read_text())
    if len(reports)!=count: raise SystemExit((name,len(reports)))
    for theorem,ax in reports:
        if not {x.strip() for x in ax.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}: raise SystemExit((theorem,ax))
print('PASS 15 named reports')
PY
echo SNUG_SWITCH_EXIT=0
