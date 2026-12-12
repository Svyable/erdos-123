#!/usr/bin/env python3
"""Byte-check Challenge/Solution statements against fc 123.lean.
Usage: python3 scripts/check-statements.py /path/to/123.lean
Positive control: fc contains both statements. Negative: mutated
3,5,11 variant must be rejected."""
import pathlib, re, sys
fc = pathlib.Path(sys.argv[1]).read_text()
root = pathlib.Path(__file__).resolve().parent.parent
thms = [r"theorem erdos_123 : ∀ a > 1, ∀ b > 1, ∀ c > 1, PairwiseCoprime a b c →\n    IsDComplete \(↑\(powers a\) \* ↑\(powers b\) \* ↑\(powers c\)\)",
        r"theorem erdos_123\.variants\.erdos_lewin_3_5_7 :\n    IsDComplete \(↑\(powers 3\) \* ↑\(powers 5\) \* ↑\(powers 7\)\)"]
for thm in thms: assert re.search(thm, fc), thm
assert not re.search(thms[1].replace("powers 7", "powers 11"), fc)
ok = True
for name in ["Challenge.lean", "Solution.lean"]:
    t = (root / name).read_text()
    for thm in thms:
        hit = bool(re.search(thm, t)); print(name, thm[:40], hit); ok &= hit
sys.exit(0 if ok else 1)
