# Erdős Problem 123: d-complete smooth sets

**Label: unconditional classical formalization (port + bridge +
corollary) — not novel mathematics, not a novel resolution, not
conditional, not a reduction.** Registry-formalization rows only.

For pairwise coprime `a, b, c > 1`, is `{a^k b^l c^m}` d-complete —
every large integer a sum of distinct such numbers, none dividing
another? (Definitions and statements verbatim from google-deepmind/
formal-conjectures `FormalConjectures/ErdosProblems/123.lean`, main
`9c07ad10`, fetched 2026-12-11.) This package proves, in Lean 4 /
Mathlib `v4.35.0-rc2`:

| Theorem | Statement | Source |
|---|---|---|
| `Erdos123.erdos_123` | main theorem, all pairwise coprime `a,b,c > 1` | GPT 5.6 prompted by Snyder (per fc); formalized by Alexeev / Star Fleet Math et al. |
| `Erdos123.erdos_123.variants.erdos_lewin_3_5_7` | `3,5,7` case | Erdős–Lewin [ErLe96]; corollary (unlinked `sorry` in fc) |

Not claimed: the open snug variant `powers_2_3_5_snug`. A full Palomar
registry scan 2026-12-11 (2,577 entries) found no entry for problem
123. In formal-conjectures the main theorem is `formal_proof`-linked
to the source formalization ported here.

## Provenance

`Solution/Port.lean` (3,367 lines) is the Star Fleet Math / Claude
Fable 5 / Colin Snyder / Formal Conjectures authors formalization
from [plby/lean-proofs `Erdos123.lean`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos123.lean)
at commit `8822f7dd` (fetched 2026-12-11; header records Lean/Mathlib
v4.33.0), copied with full attribution. That repository carries no
top-level license file (checked 2026-12-11); the original authors
retain all rights in the ported file. The namespace was renamed
`Erdos123 → Erdos123Port` because its `IsDComplete` differs in form
from formal-conjectures'; `Solution.lean` proves the definitions
agree (`∀ᶠ` vs `∃ N`, antichain vs primitive, `Smooth3` vs product of
power submonoids, pairwise-coprime forms). Port changes are listed
in `PORT-CHANGES.md`.

## Verify

```bash
lake exe cache get
lake build
lake env lean Solution.lean   # prints the axiom audit for both theorems
```

CI builds both modules and requires both theorems to depend only on
`propext`, `Classical.choice`, `Quot.sound`, with no `sorry` in the
solution path (`Challenge.lean` carries the comparator `sorry`s by
design).

Submission to Palomar and any upstream formal-conjectures PR are
Sven's per-action decisions; nothing here has been submitted.
