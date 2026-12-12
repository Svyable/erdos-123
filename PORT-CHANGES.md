# Build changes made in the port

`Solution/Port.lean` is a copy of `ErdosProblems/Erdos123.lean` from
plby/lean-proofs at commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`
(fetched 2026-12-11; Star Fleet Math, Claude Fable 5, Colin Snyder,
Formal Conjectures authors; header records Lean/Mathlib v4.33.0),
with an attribution header added. To build against Lean/Mathlib
`v4.35.0-rc2` and to coexist with the formal-conjectures definitions:

- `import Mathlib` became the module header
  `module` / `public import Mathlib` / `@[expose] public section`.
- Namespace renamed `Erdos123 → Erdos123Port` (its `IsDComplete`
  definition differs in form from formal-conjectures'; the bridge is
  proved in `Solution.lean`). Internal qualified references renamed
  to match. No statement or definition meaning changed.
- The trailing `#print axioms Erdos123.erdos_123` and its recorded
  output comment were removed (the axiom audit for the registered
  theorems lives at the end of `Solution.lean` and runs in CI).
- Any further line changes forced by the newer Mathlib are listed
  below as they are made; none may change a statement or a
  definition's meaning.

The source repository has no top-level license file (checked
2026-12-11); the original authors retain all rights in the ported
code.
