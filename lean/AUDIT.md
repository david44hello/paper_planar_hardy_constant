# Kernel axiom audit

Lean reported dependencies for 2 distinct declarations in 2 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PlanarHardy.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarHardy.theorem_1_1_sobolev` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
