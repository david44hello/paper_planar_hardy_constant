-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import PlanarHardy.Defs

@[expose] public section

/-!
# Domain Non-Degeneracy, Integrability, Bridge, and Non-Vacuous Witness Lemmas

Establishes:
1. For any open, simply connected, proper domain `Ω ⊂neq ℂ`, `frontier Ω` is nonempty,
   `0 < boundaryDist Ω w` for every `w ∈ Ω`, and a nearest boundary point `p ∈ frontier Ω`
   attaining `dist w p = boundaryDist Ω w` exists.
2. Both integrands in Theorem 1.1 (`‖u w‖² / (boundaryDist Ω w)²` and `gradNormSq u w`) are
   genuinely integrable on `Ω` for every `u ∈ C_c^∞(Ω)` (ruling out default-zero integrals).
3. `gradNormSqReal` agrees with the standard Euclidean gradient on `ℝ × ℝ`.
4. Concrete non-vacuous witness: `ball (0 : ℂ) 1` satisfies all domain hypotheses and supports
   a nonzero `u ∈ C_c^∞(ball 0 1)` with strictly positive weighted `L²` integral.
-/

namespace PlanarHardy.Proofs

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Topology

/-- Every open, nonempty, proper subset `Ω ⊂neq ℂ` has nonempty boundary `frontier Ω`. -/
theorem frontier_nonempty_of_proper {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_proper : Ω ≠ Set.univ) : (frontier Ω).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hclopen : IsClopen Ω := by
    refine ⟨?_, hΩ_open⟩
    rw [← frontier_subset_iff_isClosed, h_empty]
    exact empty_subset Ω
  rcases isClopen_iff.mp hclopen with h0 | huniv
  · exact hΩ_ne.ne_empty h0
  · exact hΩ_proper huniv

/-- Every open, simply connected, proper domain `Ω ⊂neq ℂ` has strictly positive boundary distance
`0 < boundaryDist Ω w` at every point `w ∈ Ω`. -/
theorem boundaryDist_pos {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hΩ_proper : Ω ≠ Set.univ) {w : ℂ} (hw : w ∈ Ω) :
    0 < boundaryDist Ω w := by
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_proper hΩ_open hΩ_sc.nonempty hΩ_proper
  rw [boundaryDist, ← isClosed_frontier.notMem_iff_infDist_pos hfr_ne]
  intro hmem
  exact hmem.2 (by rwa [hΩ_open.interior_eq])

/-- At every point `w ∈ Ω` of an open, simply connected, proper domain `Ω ⊂neq ℂ`, there exists a
nearest boundary point `p ∈ frontier Ω` (hence `p ∉ Ω`) with `dist w p = boundaryDist Ω w`. -/
theorem exists_nearest_frontier_point {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hΩ_proper : Ω ≠ Set.univ) {w : ℂ} (hw : w ∈ Ω) :
    ∃ p ∈ frontier Ω, p ∉ Ω ∧ dist w p = boundaryDist Ω w := by
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_proper hΩ_open hΩ_sc.nonempty hΩ_proper
  obtain ⟨p, hp_mem, hp_dist⟩ :=
    isClosed_frontier.exists_infDist_eq_dist hfr_ne w
  have hp_not : p ∉ Ω := fun hΩ => hp_mem.2 (by rwa [hΩ_open.interior_eq])
  exact ⟨p, hp_mem, hp_not, hp_dist.symm⟩

/-- For a real-valued `C^∞` function `f : ℂ → ℝ`, `gradNormSqReal f` is continuous on `ℂ`. -/
theorem continuous_gradNormSqReal {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (gradNormSqReal f) := by
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have h1 : Continuous (fun w => fderiv ℝ f w 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp hdf
  have hI : Continuous (fun w => fderiv ℝ f w Complex.I) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp hdf
  exact (h1.pow 2).add (hI.pow 2)

/-- If `f : ℂ → ℝ` vanishes outside `tsupport f`, then `gradNormSqReal f` also vanishes outside
`tsupport f`. -/
theorem gradNormSqReal_eq_zero_of_notMem_tsupport {f : ℂ → ℝ} {w : ℂ}
    (hw : w ∉ tsupport f) : gradNormSqReal f w = 0 := by
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hev : f =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hw] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hfd : fderiv ℝ f w = 0 := by
    simpa using hev.fderiv_eq
  simp [gradNormSqReal, hfd]

/-- Both integrands of Theorem 1.1 are genuinely integrable on `Ω` for every `u ∈ C_c^∞(Ω)`. -/
theorem integrableOn_hardy_terms {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hΩ_proper : Ω ≠ Set.univ)
    {u : ℂ → ℂ} (hu_smooth : ContDiff ℝ ∞ u)
    (hu_supp : HasCompactSupport u) (hu_sub : tsupport u ⊆ Ω) :
    IntegrableOn (fun w => ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2) Ω volume ∧
      IntegrableOn (fun w => gradNormSq u w) Ω volume := by
  have hK : IsCompact (tsupport u) := hu_supp
  constructor
  · have hcont : ContinuousOn (fun w => ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2) (tsupport u) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (hu_smooth.continuous.norm.pow 2).continuousOn
      · exact ((Metric.continuous_infDist_pt (frontier Ω)).pow 2).continuousOn
      · intro w hw
        exact pow_ne_zero 2 (boundaryDist_pos hΩ_open hΩ_sc hΩ_proper (hu_sub hw)).ne'
    have h_int_K : IntegrableOn (fun w => ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2) (tsupport u) volume :=
      hcont.integrableOn_compact hK
    have h_int_diff :
        IntegrableOn (fun w => ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2) (Ω \ tsupport u) volume := by
      refine (integrableOn_zero : IntegrableOn (fun _ : ℂ => (0 : ℝ)) (Ω \ tsupport u) volume).congr_fun
        (fun w hw => ?_) (hΩ_open.measurableSet.diff (isClosed_tsupport u).measurableSet)
      have hu0 : u w = 0 := image_eq_zero_of_notMem_tsupport hw.2
      simp [hu0]
    have h_union := h_int_K.union h_int_diff
    rwa [Set.union_sdiff_cancel hu_sub] at h_union
  · have hre_sm : ContDiff ℝ ∞ (fun z => (u z).re) := Complex.reCLM.contDiff.comp hu_smooth
    have him_sm : ContDiff ℝ ∞ (fun z => (u z).im) := Complex.imCLM.contDiff.comp hu_smooth
    have hcont : Continuous (gradNormSq u) :=
      (continuous_gradNormSqReal hre_sm).add (continuous_gradNormSqReal him_sm)
    have hsupp : HasCompactSupport (gradNormSq u) := by
      refine HasCompactSupport.of_support_subset_isCompact hK fun w hw => ?_
      by_contra hnot
      have hre_not : w ∉ tsupport (fun z => (u z).re) := fun h => hnot (tsupport_comp_subset Complex.zero_re u h)
      have him_not : w ∉ tsupport (fun z => (u z).im) := fun h => hnot (tsupport_comp_subset Complex.zero_im u h)
      have h0 : gradNormSq u w = 0 := by
        simp [gradNormSq, gradNormSqReal_eq_zero_of_notMem_tsupport hre_not,
          gradNormSqReal_eq_zero_of_notMem_tsupport him_not]
      exact hw h0
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

/-- Bridge theorem: `gradNormSqReal f w` agrees with the standard Euclidean gradient squared
computed in `ℝ × ℝ` coordinates `(x, y) ↦ f (x + y * i)`. -/
theorem gradNormSqReal_eq_prod_coords {f : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) :
    gradNormSqReal f w =
      (fderiv ℝ (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (w.re, w.im) (1, 0)) ^ 2 +
      (fderiv ℝ (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (w.re, w.im) (0, 1)) ^ 2 := by
  let e : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have he_apply : ∀ p : ℝ × ℝ, e p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    intro ⟨a, b⟩
    apply Complex.ext <;> simp [e]
  have hcomp_eq : (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) = f ∘ e := by
    funext p; exact congrArg f (he_apply p).symm
  have hew : e (w.re, w.im) = w := by
    apply Complex.ext <;> simp [e]
  have hfd : fderiv ℝ (f ∘ e) (w.re, w.im) = (fderiv ℝ f w).comp e := by
    have h1 : HasFDerivAt (f ∘ e) ((fderiv ℝ f (e (w.re, w.im))).comp e) (w.re, w.im) :=
      (hew.symm ▸ hf).hasFDerivAt.comp (w.re, w.im) e.hasFDerivAt
    rw [hew] at h1
    exact h1.fderiv
  have he1 : e (1, 0) = (1 : ℂ) := by rw [he_apply]; simp
  have he2 : e (0, 1) = Complex.I := by rw [he_apply]; simp
  rw [hcomp_eq, hfd]
  simp only [ContinuousLinearMap.comp_apply, he1, he2, gradNormSqReal]

/-- The open unit disc `ball (0 : ℂ) 1` is simply connected (via contractibility of convex sets). -/
theorem isSimplyConnected_unitBall : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace (nonempty_ball.mpr zero_lt_one)
  rw [IsSimplyConnected]
  infer_instance

/-- Concrete non-vacuous witness: the open unit disc `ball (0 : ℂ) 1` satisfies all domain
hypotheses of Theorem 1.1 and admits a smooth compactly supported complex function `u ∈ C_c^∞(𝔻)`
with strictly positive weighted `L²` integral. -/
theorem witness_unitDisk_nonzero_bump :
    let Ω : Set ℂ := Metric.ball 0 1
    IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ Set.univ ∧
      ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧
        0 < ∫ w in Ω, ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 := by
  intro Ω
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_sc : IsSimplyConnected Ω := isSimplyConnected_unitBall
  have hΩ_proper : Ω ≠ Set.univ := by
    intro h
    have hmem : (2 : ℂ) ∈ Ω := by rw [h]; trivial
    simp [Ω] at hmem
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let u : ℂ → ℂ := fun w => ((b w : ℝ) : ℂ)
  have hu_smooth : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hsupp_sub : tsupport u ⊆ closedBall (0 : ℂ) (1 / 2) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro w hw
    have hbw : b w ≠ 0 := by
      intro h0; exact hw (by simp [u, h0])
    have : w ∈ Function.support b := hbw
    rw [b.support_eq] at this
    exact ball_subset_closedBall this
  have hu_supp : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (1 / 2))
      (subset_tsupport u |>.trans hsupp_sub)
  have hu_sub : tsupport u ⊆ Ω :=
    hsupp_sub.trans (closedBall_subset_ball (by norm_num))
  have hint : IntegrableOn (fun w => ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2) Ω volume :=
    (integrableOn_hardy_terms hΩ_open hΩ_sc hΩ_proper hu_smooth hu_supp hu_sub).1
  have hpos : 0 < ∫ w in Ω, ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 := by
    have hsub_ball : Metric.ball (0 : ℂ) (1 / 4) ⊆ Ω := ball_subset_ball (by norm_num)
    have h1 : (1 : ℂ) ∈ frontier Ω := by
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm]
      simp
    have hbound : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 4),
        (1 / 4 : ℝ) ≤ ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 := by
      intro w hw
      have hbw1 : b w = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hw)
      have hunorm : ‖u w‖ = 1 := by simp [u, hbw1]
      have hdist_le : boundaryDist Ω w ≤ 2 := by
        calc boundaryDist Ω w ≤ dist w (1 : ℂ) := Metric.infDist_le_dist_of_mem h1
          _ ≤ dist w 0 + dist (0 : ℂ) 1 := dist_triangle _ _ _
          _ ≤ 1 / 4 + 1 := by
            have h1' : dist w 0 < 1 / 4 := mem_ball.mp hw
            have h2' : dist (0 : ℂ) 1 = 1 := by simp
            linarith
          _ ≤ 2 := by norm_num
      have hdist_pos : 0 < boundaryDist Ω w :=
        boundaryDist_pos hΩ_open hΩ_sc hΩ_proper (hsub_ball hw)
      rw [hunorm, one_pow]
      have hsq : (boundaryDist Ω w) ^ 2 ≤ 4 := by nlinarith
      rw [le_div_iff₀ (sq_pos_of_pos hdist_pos)]
      linarith
    have hvol_pos : (0 : ℝ) < volume.real (Metric.ball (0 : ℂ) (1 / 4)) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      refine ⟨?_, measure_ball_lt_top⟩
      exact Metric.measure_ball_pos volume 0 (by norm_num)
    have hint_small :
        IntegrableOn (fun w => ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2) (Metric.ball (0 : ℂ) (1 / 4)) volume :=
      hint.mono_set hsub_ball
    have hconst_int : IntegrableOn (fun _ : ℂ => (1 / 4 : ℝ)) (Metric.ball (0 : ℂ) (1 / 4)) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hle1 : (1 / 4 : ℝ) * volume.real (Metric.ball (0 : ℂ) (1 / 4)) ≤
        ∫ w in Metric.ball (0 : ℂ) (1 / 4), ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 := by
      have hset := setIntegral_mono_on hconst_int hint_small measurableSet_ball hbound
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using hset
    have hle2 : ∫ w in Metric.ball (0 : ℂ) (1 / 4), ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 ≤
        ∫ w in Ω, ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 :=
      setIntegral_mono_set hint (Eventually.of_forall fun w => by positivity)
        (Eventually.of_forall fun w hw => hsub_ball hw)
    nlinarith
  exact ⟨hΩ_open, hΩ_sc, hΩ_proper, u, hu_smooth, hu_supp, hu_sub, hpos⟩

end PlanarHardy.Proofs
