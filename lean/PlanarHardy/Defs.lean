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

/-!
# Core Definitions for the Universal Planar Hardy Constant Lower Bound

All definitions appearing in the compared statements of the accompanying paper
("The Hardy Constant of Simply Connected Proper Planar Domains Has Lower Bound 3/40,
Improving Ancona's 1/16", version 1).
-/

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

end PlanarHardy
