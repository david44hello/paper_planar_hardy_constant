-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace PlanarHardy

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

/-- Euclidean distance from `w ∈ ℂ` to the topological boundary `∂Ω = frontier Ω` of `Ω ⊆ ℂ`. -/
noncomputable def boundaryDist (Ω : Set ℂ) (w : ℂ) : ℝ :=
  Metric.infDist w (frontier Ω)

/-- Squared Euclidean norm of the gradient of a real-valued function `f : ℂ → ℝ` at `w ∈ ℂ`,
computed in the standard orthonormal basis `(1, i)` of `ℂ ≅ ℝ²`:
`|∇f(w)|² = (∂_x f(w))² + (∂_y f(w))²`. -/
noncomputable def gradNormSqReal (f : ℂ → ℝ) (w : ℂ) : ℝ :=
  (fderiv ℝ f w 1) ^ 2 + (fderiv ℝ f w Complex.I) ^ 2

/-- Squared Euclidean norm of the gradient of a complex-valued function `u : ℂ → ℂ` at `w ∈ ℂ`,
defined as `|∇u(w)|² = |∇(Re u)(w)|² + |∇(Im u)(w)|²` under the identification `ℂ ≅ ℝ²`. -/
noncomputable def gradNormSq (u : ℂ → ℂ) (w : ℂ) : ℝ :=
  gradNormSqReal (fun z => (u z).re) w + gradNormSqReal (fun z => (u z).im) w

/-- **Theorem 1.1 (Universal planar Hardy constant lower bound `3/40`).**
For every open, simply connected (hence nonempty and connected) proper domain `Ω ⊂neq ℂ`
and every smooth compactly supported complex-valued function `u ∈ C_c^∞(Ω)`
(i.e. `ContDiff ℝ ∞ u`, `HasCompactSupport u`, and `tsupport u ⊆ Ω`),
`(3 / 40) ∫_Ω |u(w)|² / dist(w, ∂Ω)² dA ≤ ∫_Ω |∇u(w)|² dA`. -/
theorem theorem_1_1 {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hΩ_proper : Ω ≠ Set.univ)
    {u : ℂ → ℂ} (hu_smooth : ContDiff ℝ ∞ u)
    (hu_supp : HasCompactSupport u) (hu_sub : tsupport u ⊆ Ω) :
    (3 / 40 : ℝ) * ∫ w in Ω, ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 ≤
      ∫ w in Ω, gradNormSq u w := by
  sorry

/-- **Remark after Theorem 1.1. Fatou's lemma given a smooth approximating sequence.**
For every open, simply connected proper domain `Ω ⊂neq ℂ`, every a.e.-strongly-measurable
function `u : ℂ → ℂ` on `Ω` approximated a.e. on `Ω` by a sequence `uSeq n ∈ C_c^∞(Ω)`
whose Dirichlet energies `∫_Ω |∇(uSeq n)|² dA` converge to `E : ℝ`,
the weighted function `w ↦ ‖u w‖² / dist(w, ∂Ω)²` is integrable on `Ω` and satisfies
`(3 / 40) ∫_Ω |u(w)|² / dist(w, ∂Ω)² dA ≤ E`. -/
theorem theorem_1_1_sobolev {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hΩ_proper : Ω ≠ Set.univ)
    {u : ℂ → ℂ} (hu_meas : AEStronglyMeasurable u (volume.restrict Ω))
    {uSeq : ℕ → ℂ → ℂ}
    (hseq_smooth : ∀ n, ContDiff ℝ ∞ (uSeq n))
    (hseq_supp : ∀ n, HasCompactSupport (uSeq n))
    (hseq_sub : ∀ n, tsupport (uSeq n) ⊆ Ω)
    (hseq_ae : ∀ᵐ w ∂(volume.restrict Ω),
      Filter.Tendsto (fun n => uSeq n w) Filter.atTop (nhds (u w)))
    {E : ℝ}
    (hE_tendsto : Filter.Tendsto (fun n => ∫ w in Ω, gradNormSq (uSeq n) w) Filter.atTop (nhds E)) :
    IntegrableOn (fun w => ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2) Ω volume ∧
      (3 / 40 : ℝ) * ∫ w in Ω, ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 ≤ E := by
  sorry

end PlanarHardy
