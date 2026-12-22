# Lean 4 formalisation: Conjecture 1.4 of Balogh–Clemen–Lidický is false

Lean `v4.37.0-rc2`, Mathlib `v4.37.0-rc2`. No `sorry`, no `native_decide`; only the standard axioms
`propext`, `Classical.choice`, `Quot.sound` (see `axioms.log`).

| File | Content |
|---|---|
| `BCL/Finite.lean` | every `k ≥ 6` vertices of the Clebsch graph span at least `k - 4` edges (kernel-checked search) |
| `BCL/Quadratic.lean` | the minimum of the quadratic form with prescribed class sizes (concavity argument) |
| `BCL/Blowup.lean` | blow-ups, edge counts, lower bound and attainment |
| `BCL/Main.lean` | statement of the conjecture, `graph_min`, `example_19_32`, `not_conjectureAt`, `not_conjecture14` |

To check: `lake exe cache get && lake build && lake env lean Axioms.lean`.

What a reader has to compare by eye with the paper of Balogh, Clemen and Lidický: the definitions `edgesIn`
(`BCL/Blowup.lean`), `threshold`, `ConjectureAt` and `Conjecture14` (`BCL/Main.lean`).
