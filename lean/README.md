<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs build with Lean's own kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the two compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_planar_hardy_constant/
<!-- LIVE-LINKS-END -->

# The Hardy Constant of Simply Connected Proper Planar Domains Has Lower Bound 3/40, Improving Ancona's 1/16

Theorem numbers as in version 1 of the paper.

The paper is dated December 27, 2026 (Zenodo DOI `10.5281/zenodo.25679807`; concept DOI `10.5281/zenodo.25679806`). The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_planar_hardy_constant).

Theorem 1.1 of the paper (`PlanarHardy.theorem_1_1`) and a sequence form of the `H_0^1(Ω)` remark that follows it (`PlanarHardy.theorem_1_1_sobolev`) are proved unconditionally from Mathlib in two comparison statements using only Lean's three standard axioms. No step of the proof of Theorem 1.1 is assumed, no external literature result is assumed, no custom Lean axiom is declared, and no external computer check is used. In `PlanarHardy.theorem_1_1_sobolev`, the approximating sequence `uSeq` in `C_c^∞(Ω)` and the limit `E` of its Dirichlet energies are hypotheses.

| Statement | Conclusion in Lean | Assumptions |
| --- | --- | --- |
| Theorem 1.1 (`PlanarHardy.theorem_1_1`) | `(3 / 40) * ∫ w in Ω, ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 ≤ ∫ w in Ω, gradNormSq u w`. | `Ω : Set ℂ` is open (`IsOpen Ω`), simply connected (`IsSimplyConnected Ω`, hence nonempty and path-connected), and proper (`Ω ≠ Set.univ`); `u : ℂ → ℂ` is smooth (`ContDiff ℝ ∞ u`) with compact support (`HasCompactSupport u`) contained in `Ω` (`tsupport u ⊆ Ω`). |
| Remark after Theorem 1.1 (`PlanarHardy.theorem_1_1_sobolev`) | `IntegrableOn (fun w => ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2) Ω volume` and `(3 / 40) * ∫ w in Ω, ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 ≤ E`. | `Ω : Set ℂ` is open, simply connected, and proper; `u : ℂ → ℂ` is a.e. strongly measurable on `Ω`; `uSeq : ℕ → ℂ → ℂ` is a sequence in `C_c^∞(Ω)` (`ContDiff ℝ ∞ (uSeq n)`, `HasCompactSupport (uSeq n)`, `tsupport (uSeq n) ⊆ Ω`) converging to `u` a.e. on `Ω` whose Dirichlet energies `∫ w in Ω, gradNormSq (uSeq n) w` converge to `E : ℝ`. |

The companion `PlanarHardy.theorem_1_1_sobolev` proves the Fatou step in the remark after Theorem 1.1. For `u ∈ H_0^1(Ω)`, approximation in `H^1` by functions in `C_c^∞(Ω)` gives convergence of Dirichlet energies and, along a subsequence, convergence almost everywhere. Lean assumes the sequence and both limits. Defining `H_0^1(Ω)` and identifying `E` with the energy of `u` lie outside this proof.

- [Core definitions](PlanarHardy/Defs.lean)
- [Top-level theorem statements](PlanarHardy/Paper/Statements.lean)
- [Comparison statements](RegistryChallenge.lean)
- [Proof guide](WHAT_TO_READ.md)
- [Claim map](CLAIM_MAP.tsv)

## How to verify

Install Lean with [elan](https://github.com/leanprover/elan), Python 3, and Bash. The toolchain and manifest pin Lean and Mathlib to `v4.37.1`. From this folder run

```sh
bash scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

The first command verifies the frozen statement checksums, scans all Lean files for prohibited constructs, builds the library, and confirms that each declaration named in `CLAIM_MAP.tsv` uses only Lean's three standard axioms and matches the recorded kernel axiom report, ending with `PASS Build, source scan and mapped declaration audit.` The second prints the theorem types and kernel axiom dependencies for both declarations. The third compares the two proved theorems in [RegistrySolution.lean](RegistrySolution.lean) against the two intentionally open statements in [RegistryChallenge.lean](RegistryChallenge.lean) via [comparator.json](comparator.json), ending with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
