# Reading the formalization

Theorem numbers refer to version 1 of *The Hardy Constant of Simply Connected Proper Planar Domains Has Lower Bound 3/40, Improving Ancona's 1/16*, dated December 27, 2026 (Zenodo DOI `10.5281/zenodo.25679807`; concept DOI `10.5281/zenodo.25679806`).

Start with [the top-level statements](PlanarHardy/Paper/Statements.lean) and [the core definitions](PlanarHardy/Defs.lean). The file [RegistryChallenge.lean](RegistryChallenge.lean) restates the three definitions used by the compared statement(s) and leaves their proof bodies open (`sorry`) for verification with `lake comparator`. The file [RegistrySolution.lean](RegistrySolution.lean) imports the complete proofs.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope and axioms

`PlanarHardy.theorem_1_1` proves Theorem 1.1 for every open, simply connected proper planar domain `Ω ⊂neq ℂ` and every `u ∈ C_c^∞(Ω)`. The companion `PlanarHardy.theorem_1_1_sobolev` takes a smooth approximating sequence and convergence of its Dirichlet energies as hypotheses. It applies Fatou's lemma to prove integrability and the weighted bound. Both proofs use only Lean's three standard axioms. They assume no literature result or external computation.

## Definitions and absence of silent defaults

All three definitions used by the statements live in [PlanarHardy/Defs.lean](PlanarHardy/Defs.lean), in the same order as in [RegistryChallenge.lean](RegistryChallenge.lean):

- **Boundary distance (`boundaryDist Ω w := Metric.infDist w (frontier Ω)`):** Both declarations assume `IsOpen Ω`, `IsSimplyConnected Ω` (which in Mathlib requires `Ω.Nonempty` and `IsPathConnected Ω`), and `Ω ≠ Set.univ`. In [PlanarHardy/Proofs/Witnesses.lean](PlanarHardy/Proofs/Witnesses.lean), `frontier_nonempty_of_proper` proves `(frontier Ω).Nonempty`, `boundaryDist_pos` proves `0 < boundaryDist Ω w` for every `w ∈ Ω`, and `exists_nearest_frontier_point` proves that a nearest boundary point `p ∈ frontier Ω` attaining `dist w p = boundaryDist Ω w` exists. Thus `boundaryDist Ω w` never hits Mathlib's `infDist _ ∅ = 0` fallback or division by zero on `Ω`.
- **Euclidean gradient squared (`gradNormSqReal`, `gradNormSq`):** Defined in the standard orthonormal basis `(1, i)` of `ℂ ≅ ℝ²` as `gradNormSqReal f w = (fderiv ℝ f w 1)^2 + (fderiv ℝ f w Complex.I)^2` and `gradNormSq u w = gradNormSqReal (fun z => (u z).re) w + gradNormSqReal (fun z => (u z).im) w`. In `Witnesses.lean`, `gradNormSqReal_eq_prod_coords` proves exact agreement for any `f` differentiable at `w` (`DifferentiableAt ℝ f w`) with the standard partial derivatives `(∂_x f)^2 + (∂_y f)^2` on `ℝ × ℝ` (via `Complex.equivRealProdCLM`).
- **Integrability and non-vacuous witness:** For any `u ∈ C_c^∞(Ω)` (`ContDiff ℝ ∞ u`, `HasCompactSupport u`, `tsupport u ⊆ Ω`), `Witnesses.lean` proves `integrableOn_hardy_terms`: both `w ↦ ‖u w‖^2 / (boundaryDist Ω w)^2` and `w ↦ gradNormSq u w` are `IntegrableOn` `Ω` (because `tsupport u` is compact in `Ω`, so `boundaryDist Ω` has a positive lower bound on `tsupport u` and both integrands are continuous with compact support inside `Ω`). Thus neither Bochner integral in `theorem_1_1` ever falls back to Mathlib's `0` default for non-integrable functions. In `theorem_1_1_sobolev`, `IntegrableOn` of `w ↦ ‖u w‖^2 / (boundaryDist Ω w)^2` on `Ω` is proved explicitly as part of the conclusion via Fatou's lemma. In addition, `Witnesses.lean` proves `isSimplyConnected_unitBall` and compiles the concrete non-vacuous witness `witness_unitDisk_nonzero_bump` on `Metric.ball (0 : ℂ) 1` using `ContDiffBump`, showing strictly positive weighted integral.
- **Sobolev remark formulation:** Rather than defining a separate weak-derivative Sobolev space `H_0^1(Ω)`, `theorem_1_1_sobolev` assumes an a.e.-strongly-measurable function `u : ℂ → ℂ` on `Ω` and a sequence `uSeq n ∈ C_c^∞(Ω)` converging to `u` a.e. on `Ω` whose Dirichlet energies converge to `E : ℝ`, and proves integrability together with the bound `≤ E`. That every `u ∈ H_0^1(Ω)` admits such a sequence with `E = ∫_Ω |∇u|^2 dA` is standard and is not proved in Lean.

## Proof architecture and relation to the manuscript

In the normalized disk coordinates at zero, write `U = W + 2 D X` with `W = ∇D − (D/2) ∇L`. The product rule for `div(2 D X)` contributes `2 X · ∇D`. In `div U − 2 X · U`, the term `−2 X · W` contributes `−2 X · ∇D`. They cancel. See `hdivUG0` in `HyperbolicField.lean`.

For the earlier bound and open problem, see [Ancona (1986)](https://doi.org/10.1112/jlms/s2-34.2.274) and [Barbatis, Problem 1](https://arxiv.org/abs/2311.08017).

The formalization follows the manuscript's argument, working directly on the unit disk `𝔻 = Metric.ball (0 : ℂ) 1` equipped with its curvature-`(-1)` hyperbolic metric `ds = 2 |dz| / (1 - |z|^2)`. In `PlanarHardy/Proofs/HyperbolicField.lean`, Lean defines the base field `X_disk` on the unit disk by an explicit formula and proves that its Euclidean norm is `1 / (1 - ‖z‖^2)` and its Euclidean divergence is `2 / (1 - ‖z‖^2)^2` (which rescale by `(1 - ‖z‖^2)/2` and its square to curvature-`(-1)` hyperbolic norm `1/2` and hyperbolic divergence `1/2`, matching the Cayley pullback of `-∇_hyp log √y` from the upper half-plane with `ds = |dz| / y`; the rescaling and Cayley pullback identities are not stated as Lean theorems). The corrected vector field `V_disk = X_disk + U_disk / 30` satisfies the Euclidean-coordinate form of the curvature-`(-1)` hyperbolic divergence bound (2.1) everywhere on `𝔻`, and the Hardy inequality is transferred to `Ω` via a single Riemann map `Φ : 𝔻 → Ω`.

| Module | Role |
| --- | --- |
| `PlanarHardy/Defs.lean` | All three core definitions (`boundaryDist`, `gradNormSqReal`, `gradNormSq`) referenced by the statements. |
| `PlanarHardy/Proofs/Witnesses.lean` | Nonempty frontier, positivity and attainment of `boundaryDist`, integrability of both Hardy integrands, agreement of `gradNormSqReal` with `ℝ²` partial derivatives for differentiable functions, and compiled nonzero bump witness on `ball 0 1`. |
| `PlanarHardy/Proofs/AlgebraicCore.lean` | Sections 3–4 elementary algebra: Cauchy–Schwarz bound `norm(v)^2 ≤ 32h/15`, eq. (3.2) `coeff_gain_3_2`, saving identity `(1 + x)^2 - R^2 = (1 + x)h + x * norm(1 + r)^2`, eq. (3.3) `combined_saving_3_3`, `norm(U)^2 ≤ 21D/4`, quartic positivity `93 - 127x - 25x^2 + 40x^3 + 25x^4 > 0` on `[0, 1]`, and pointwise lower bound `pointwise_hardy_bound`. |
| `PlanarHardy/Proofs/RiemannBridge.lean` | Bridges Mathlib's `IsSimplyConnected` and `Complex.exists_continuousOn_pow_eq` (from `Mathlib.Analysis.Complex.BranchLogRoot`) to the planar Riemann mapping theorem (`PlanarHardy/External/RiemannMapping.lean`), producing a biholomorphism `Φ : 𝔻 → Ω` with nonvanishing derivative. |
| `PlanarHardy/Proofs/OmittedValue.lean` | Section 3 exterior odd square-root map `F(ζ) = ζ q(ζ⁻²)` and Gronwall's area theorem (via `PlanarHardy/External/AreaTheorem.lean`), proving eq. (3.1) (`area_bound_3_1`), the omitted-value Möbius transform (`omitted_value_area_bound`), and the reciprocal Taylor coefficient relations (`recip_taylor_relations`). |
| `PlanarHardy/Proofs/HyperbolicField.lean` | Sections 2 and 4 planar vector calculus (`gradC`, `divC`, `dotC`), conformal covariance under holomorphic maps, disk fields `X_disk`, `L_disk`, `m_disk`, `D_disk`, `W_disk`, `U_disk`, `V_disk`, smoothness `contDiffOn_V_disk`, disk automorphism invariance, local jets eq. (2.2) and `div W` / `W` formulas (`local_jets_at_zero`, with `ΔD` computed inside its proof), and global pointwise divergence inequality eq. (2.1) in Euclidean coordinates (`pointwise_V_disk_bound`). |
| `PlanarHardy/Proofs/IntegralReduction.lean` | Planar divergence theorem for `C_c^1(ℂ)` fields via Fubini and 1D FTC (`integral_divC_eq_zero`), hyperbolic Hardy integration by parts on `𝔻` (`hardy_ibp_on_unitBall`), conformal invariance of Dirichlet energy (`abs_det_fderiv_holo`, `theorem_1_1_real`), real/imaginary split (`theorem_1_1_proof`), and Fatou's lemma (`theorem_1_1_sobolev_proof`). |
| `PlanarHardy/External/` | Seven Apache-2.0 support files (planar Riemann mapping theorem and Gronwall exterior area theorem; see `../NOTICE`). |
| `PlanarHardy/Paper/Statements.lean` | Top-level module exposing `PlanarHardy.theorem_1_1` and `PlanarHardy.theorem_1_1_sobolev`. |

## Third-party attribution and reused Apache-2.0 modules

The seven files in `PlanarHardy/External/` adapt Apache-2.0 Lean 4 formalizations for Lean `v4.37.1` module mode:

- `LogIncrement.lean`, `Degree.lean`, `UnivalentArea.lean`: adapted from `https://github.com/openai/math` (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, `lean/OAI/Analysis/IntegralMeans/`), Apache-2.0.
- `RiemannMapping.lean`: adapted from `https://github.com/david44hello/paper_dual-mean-value-conjecture` (commit `1f8423960e471aa10ba3b1ae6bc55e39bf3e20d7`, `lean/DualSmale/Proofs/RiemannMappingFull.lean`), Apache-2.0.
- `DiscIntegral.lean`, `PolynomialArea.lean`, `AreaTheorem.lean`: adapted from `https://github.com/david44hello/paper_avkhadiev-wirths-2006-generalized-goodman` (commit `9f8e1c9dc4941782fa0f45bbcb0e3130a575031f`, `lean/Goodman/PlaneDegree/`), Apache-2.0.

See `../NOTICE` and `../licenses/Apache-2.0.txt` for full notices and license text.

## Verification

From the `lean/` directory:

- `bash scripts/check.sh` verifies frozen statement checksums, scans all Lean files for prohibited constructs (allowing `sorry` only in `RegistryChallenge.lean`), builds the library, and checks that each declaration listed in `CLAIM_MAP.tsv` uses only Lean's three standard axioms and matches the recorded kernel axiom report.
- `lake env lean PrintAxioms.lean` prints the types and kernel axiom dependencies of the declared target(s).
- `lake --no-cache comparator` verifies that the proved theorem(s) in `RegistrySolution` match the open statement(s) in `RegistryChallenge` (via `comparator.json`) using only Lean's three standard axioms.
- Independent proof-term checking can additionally be run with `nanoda` via `lake --no-cache comparator`.
