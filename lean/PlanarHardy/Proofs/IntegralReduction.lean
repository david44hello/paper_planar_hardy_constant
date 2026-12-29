-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PlanarHardy.Proofs.HyperbolicField

@[expose] public section

/-!
# Sections 1–2: Integration by Parts, Conformal Transfer, and Proof of Theorem 1.1

Combines:
1. Planar divergence theorem for `C_c^1(ℂ)` vector fields via Fubini + 1D FTC (`integral_divC_eq_zero`).
2. Hyperbolic Hardy integration-by-parts identity on the unit disc `𝔻` (`hardy_ibp_on_unitBall`).
3. Under a Riemann map `Φ : 𝔻 → Ω`, Dirichlet energy is conformally invariant. The
   weighted integral pulls back with weight `‖Φ′(z)‖² / boundaryDist Ω (Φ z)²`
   (`abs_det_fderiv_holo`, `theorem_1_1_real`).
4. Real/imaginary split -> **`theorem_1_1_proof`**, and Fatou's lemma -> **`theorem_1_1_sobolev_proof`**.
-/

namespace PlanarHardy.Proofs

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Topology ENNReal

/-! ### Part 1: Divergence of a `C_c^1(ℂ)` Vector Field Integrates to Zero -/

lemma integral_deriv_eq_zero_of_compactSupport {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) : ∫ t : ℝ, deriv g t = 0 := by
  obtain ⟨R, hR_sub⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 1 + 1
  have hM_pos : 0 < M := by positivity
  have hzero : ∀ t : ℝ, M ≤ |t| → g t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ closedBall (0 : ℝ) R := hR_sub (subset_tsupport g hne)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
    have : R < M := by dsimp only [M]; linarith [le_max_left R 1]
    linarith
  have hd_zero : ∀ t : ℝ, M < |t| → deriv g t = 0 := by
    intro t ht
    have hopen : IsOpen {s : ℝ | M < |s|} := isOpen_lt continuous_const continuous_abs
    have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact hzero s hs.le
    simpa using hev.deriv_eq
  have hd_cont : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hset_eq : ∫ t : ℝ, deriv g t = ∫ t in Ioc (-M) M, deriv g t := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with hle | hgt
    · by_cases heq : t = -M
      · have hopen : IsOpen {s : ℝ | R < |s|} := isOpen_lt continuous_const continuous_abs
        have hlt : R < |t| := by
          rw [heq, abs_neg, abs_of_pos hM_pos]
          dsimp only [M]; linarith [le_max_left R 1]
        have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hlt] with s hs
          by_contra hne
          have hmem : s ∈ closedBall (0 : ℝ) R := hR_sub (subset_tsupport g hne)
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
          linarith
        simpa using hev.deriv_eq
      · exact hd_zero t (by rw [abs_of_neg (by linarith)]; linarith [lt_of_le_of_ne hle heq])
    · exact hd_zero t (by rw [abs_of_pos (by linarith)]; linarith)
  rw [hset_eq, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (hg.differentiable (by simp)).differentiableAt)
      (hd_cont.intervalIntegrable (-M) M)]
  rw [hzero M (by rw [abs_of_pos hM_pos]), hzero (-M) (by rw [abs_neg, abs_of_pos hM_pos]), sub_self]

/-- For any `C^1` compactly supported planar vector field `F : ℂ → ℂ`,
`∫ z : ℂ, divC F z ∂volume = 0`. -/
theorem integral_divC_eq_zero {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F) :
    ∫ z : ℂ, divC F z ∂volume = 0 := by
  let e := Complex.equivRealProdCLM.symm
  have he_apply : ∀ p : ℝ × ℝ, e p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    intro ⟨a, b⟩; apply Complex.ext <;> simp [e]
  have hvp : MeasurePreserving Complex.measurableEquivRealProd.symm (volume.prod volume) volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have htransf : ∫ z : ℂ, divC F z ∂volume = ∫ p : ℝ × ℝ, divC F (e p) ∂(volume.prod volume) := by
    have h1 := (hvp.integral_comp' (g := divC F)).symm
    exact h1.trans (integral_congr_ae (Eventually.of_forall fun p => by
      have hp : Complex.measurableEquivRealProd.symm p = e p := by
        apply Complex.ext <;> simp [e]
      dsimp only
      rw [hp]))
  rw [htransf]
  let d1 : ℝ × ℝ → ℝ := fun p => (fderiv ℝ F (e p) 1).re
  let d2 : ℝ × ℝ → ℝ := fun p => (fderiv ℝ F (e p) Complex.I).im
  have hd_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hd1_cont : Continuous d1 :=
    Complex.reCLM.continuous.comp
      (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hd_cont).comp e.continuous)
  have hd2_cont : Continuous d2 :=
    Complex.imCLM.continuous.comp
      (((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hd_cont).comp e.continuous)
  have hK_prod : IsCompact (e ⁻¹' tsupport F) :=
    e.toHomeomorph.isClosedEmbedding.isCompact_preimage hsupp
  have hd1_supp : HasCompactSupport d1 := by
    refine HasCompactSupport.of_support_subset_isCompact hK_prod fun p hp => ?_
    by_contra hnot
    have hnot' : e p ∉ tsupport F := hnot
    have hopen : IsOpen (tsupport F)ᶜ := (isClosed_tsupport F).isOpen_compl
    have hev : F =ᶠ[𝓝 (e p)] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hnot'] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have h0 : fderiv ℝ F (e p) = 0 := by simpa using hev.fderiv_eq
    exact hp (by simp [d1, h0])
  have hd2_supp : HasCompactSupport d2 := by
    refine HasCompactSupport.of_support_subset_isCompact hK_prod fun p hp => ?_
    by_contra hnot
    have hnot' : e p ∉ tsupport F := hnot
    have hopen : IsOpen (tsupport F)ᶜ := (isClosed_tsupport F).isOpen_compl
    have hev : F =ᶠ[𝓝 (e p)] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hnot'] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have h0 : fderiv ℝ F (e p) = 0 := by simpa using hev.fderiv_eq
    exact hp (by simp [d2, h0])
  have hd1_int : Integrable d1 (volume.prod volume) := hd1_cont.integrable_of_hasCompactSupport hd1_supp
  have hd2_int : Integrable d2 (volume.prod volume) := hd2_cont.integrable_of_hasCompactSupport hd2_supp
  have hsplit : (fun p : ℝ × ℝ => divC F (e p)) = fun p => d1 p + d2 p := rfl
  rw [hsplit, integral_add hd1_int hd2_int]
  have hint1 : ∫ p : ℝ × ℝ, d1 p ∂(volume.prod volume) = 0 := by
    rw [integral_prod_symm d1 hd1_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    let g : ℝ → ℝ := fun x => (F (e (x, y))).re
    have hg_sm : ContDiff ℝ 1 g := by
      have hline : ContDiff ℝ 1 (fun x : ℝ => e (x, y)) :=
        e.contDiff.comp (contDiff_id.prodMk contDiff_const)
      exact Complex.reCLM.contDiff.comp (hF.comp hline)
    have hg_supp : HasCompactSupport g := by
      obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℂ)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) fun x hx => ?_
      have hFne : F (e (x, y)) ≠ 0 := fun h0 => hx (by simp [g, h0])
      have hmem : e (x, y) ∈ closedBall (0 : ℂ) R := hR (subset_tsupport F hFne)
      rw [mem_closedBall_zero_iff] at hmem ⊢
      have hre_le : |x| ≤ ‖e (x, y)‖ := by
        have : (e (x, y)).re = x := by simp [e]
        rw [← this]; exact Complex.abs_re_le_norm _
      rw [Real.norm_eq_abs]; linarith
    have hderiv_eq : ∀ x : ℝ, d1 (x, y) = deriv g x := by
      intro x
      have hline : HasDerivAt (fun t : ℝ => e (t, y)) (1 : ℂ) x := by
        have hfn : (fun t : ℝ => e (t, y)) = fun t => ((t : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I := by
          funext t; exact he_apply (t, y)
        rw [hfn]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (((y : ℝ) : ℂ) * Complex.I)
      have hF_at := (hF.differentiable (by simp)).differentiableAt (x := e (x, y))
      have hcomp : HasDerivAt g ((fderiv ℝ F (e (x, y)) 1).re) x := by
        have hFline : HasDerivAt (fun t : ℝ => F (e (t, y))) (fderiv ℝ F (e (x, y)) 1) x :=
          hF_at.hasFDerivAt.comp_hasDerivAt x hline
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hFline
      exact hcomp.deriv.symm
    simp_rw [hderiv_eq]
    exact integral_deriv_eq_zero_of_compactSupport hg_sm hg_supp
  have hint2 : ∫ p : ℝ × ℝ, d2 p ∂(volume.prod volume) = 0 := by
    rw [integral_prod d2 hd2_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    let g : ℝ → ℝ := fun y => (F (e (x, y))).im
    have hg_sm : ContDiff ℝ 1 g := by
      have hline : ContDiff ℝ 1 (fun y : ℝ => e (x, y)) :=
        e.contDiff.comp (contDiff_const.prodMk contDiff_id)
      exact Complex.imCLM.contDiff.comp (hF.comp hline)
    have hg_supp : HasCompactSupport g := by
      obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℂ)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) fun y hy => ?_
      have hFne : F (e (x, y)) ≠ 0 := fun h0 => hy (by simp [g, h0])
      have hmem : e (x, y) ∈ closedBall (0 : ℂ) R := hR (subset_tsupport F hFne)
      rw [mem_closedBall_zero_iff] at hmem ⊢
      have him_le : |y| ≤ ‖e (x, y)‖ := by
        have : (e (x, y)).im = y := by simp [e]
        rw [← this]; exact Complex.abs_im_le_norm _
      rw [Real.norm_eq_abs]; linarith
    have hderiv_eq : ∀ y : ℝ, d2 (x, y) = deriv g y := by
      intro y
      have hline : HasDerivAt (fun t : ℝ => e (x, t)) Complex.I y := by
        have hfn : (fun t : ℝ => e (x, t)) = fun t => ((x : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := by
          funext t; exact he_apply (x, t)
        rw [hfn]
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add ((x : ℂ))
      have hF_at := (hF.differentiable (by simp)).differentiableAt (x := e (x, y))
      have hcomp : HasDerivAt g ((fderiv ℝ F (e (x, y)) Complex.I).im) y := by
        have h1 : HasDerivAt g (Complex.imCLM ((fderiv ℝ F (e (x, y))) Complex.I)) y :=
          (Complex.imCLM.hasFDerivAt.comp (e (x, y)) hF_at.hasFDerivAt).comp_hasDerivAt y hline
        exact h1
      exact hcomp.deriv.symm
    simp_rw [hderiv_eq]
    exact integral_deriv_eq_zero_of_compactSupport hg_sm hg_supp
  rw [hint1, hint2, add_zero]

/-! ### Part 2: Hardy Integration-by-Parts Inequality on the Unit Disc `𝔻` -/

/-- For any real-valued `v ∈ C_c^∞(𝔻)` and any smooth vector field `V : 𝔻 → ℂ`,
`∫_𝔻 (divC V - ‖V‖²) v² ≤ ∫_𝔻 |∇v|²`. -/
theorem hardy_ibp_on_unitBall {v : ℂ → ℝ} (hv_sm : ContDiff ℝ ∞ v)
    (hv_supp : HasCompactSupport v) (hv_sub : tsupport v ⊆ ball 0 1)
    {V : ℂ → ℂ} (hV_sm : ContDiffOn ℝ ∞ V (ball 0 1)) :
    ∫ z in ball (0 : ℂ) 1, (divC V z - ‖V z‖ ^ 2) * (v z) ^ 2 ≤
      ∫ z in ball (0 : ℂ) 1, gradNormSqReal v z := by
  let F : ℂ → ℂ := fun z => ((v z ^ 2 : ℝ) : ℂ) * V z
  have hF_zero : ∀ z ∉ tsupport v, F z = 0 := by
    intro z hz
    have hv0 : v z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [F, hv0]
  have hF_sm : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · have hv2 : ContDiffAt ℝ 1 (fun w => ((v w ^ 2 : ℝ) : ℂ)) z :=
        (Complex.ofRealCLM.contDiff.comp (hv_sm.pow 2)).contDiffAt.of_le (by simp)
      have hVz : ContDiffAt ℝ 1 V z := (hV_sm.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)
      exact hv2.mul hVz
    · have hnot : z ∉ tsupport v := fun h => hz (hv_sub h)
      have hopen : IsOpen (tsupport v)ᶜ := (isClosed_tsupport v).isOpen_compl
      have hev : F =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hnot] with w hw
        exact hF_zero w hw
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hv_supp fun z hz => by
      by_contra hnot; exact hz (hF_zero z hnot)
  have hdiv_zero : ∫ z in ball (0 : ℂ) 1, divC F z = 0 := by
    have hall := integral_divC_eq_zero hF_sm hF_supp
    have hset : ∫ z in ball (0 : ℂ) 1, divC F z = ∫ z : ℂ, divC F z := by
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hnot : z ∉ tsupport v := fun h => hz (hv_sub h)
      have hopen : IsOpen (tsupport v)ᶜ := (isClosed_tsupport v).isOpen_compl
      have hev : F =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hnot] with w hw
        exact hF_zero w hw
      have h0 : fderiv ℝ F z = 0 := by simpa using hev.fderiv_eq
      simp [divC, h0]
    rw [hset, hall]
  -- Pointwise expansion on `ball 0 1`
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      (divC V z - ‖V z‖ ^ 2) * (v z) ^ 2 ≤ gradNormSqReal v z + divC F z := by
    intro z hz
    have hv_at : DifferentiableAt ℝ v z := (hv_sm.differentiable (by simp)).differentiableAt
    have hV_at : DifferentiableAt ℝ V z :=
      (hV_sm.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdivF : divC F z = (v z) ^ 2 * divC V z + 2 * v z * dotC (gradC v z) (V z) := by
      have hv2_at : DifferentiableAt ℝ (fun w => v w ^ 2) z := hv_at.pow 2
      dsimp only [F]
      rw [divC_real_mul hv2_at hV_at]
      have hgrad_sq : gradC (fun w => v w ^ 2) z = ((2 * v z : ℝ) : ℂ) * gradC v z := by
        have hd : HasFDerivAt (fun w => v w ^ 2) ((2 * v z) • fderiv ℝ v z) z := by
          have h1 : HasFDerivAt (fun w => v w * v w) (v z • fderiv ℝ v z + v z • fderiv ℝ v z) z :=
            hv_at.hasFDerivAt.fun_mul hv_at.hasFDerivAt
          have h2 : HasFDerivAt (fun w => v w ^ 2) (v z • fderiv ℝ v z + v z • fderiv ℝ v z) z := by
            simpa [sq] using h1
          refine h2.congr_fderiv ?_
          ext w; simp; ring
        apply Complex.ext <;> simp [gradC, hd.fderiv]
      rw [hgrad_sq]
      simp only [dotC, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring
    have hnn : 0 ≤ ‖gradC v z + ((v z : ℝ) : ℂ) * V z‖ ^ 2 := sq_nonneg _
    have hexp : ‖gradC v z + ((v z : ℝ) : ℂ) * V z‖ ^ 2 =
        gradNormSqReal v z + 2 * v z * dotC (gradC v z) (V z) + (v z) ^ 2 * ‖V z‖ ^ 2 := by
      rw [← sq_norm_gradC, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [dotC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    linarith
  -- Integrability of all three terms on `ball 0 1`
  have hint_lhs : IntegrableOn (fun z => (divC V z - ‖V z‖ ^ 2) * (v z) ^ 2) (ball 0 1) volume := by
    have hcont_K : ContinuousOn (fun z => (divC V z - ‖V z‖ ^ 2) * (v z) ^ 2) (tsupport v) := by
      have hfdV : ContinuousOn (fderiv ℝ V) (ball 0 1) :=
        hV_sm.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
      have hdivV : ContinuousOn (divC V) (ball 0 1) :=
        (Complex.reCLM.continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hfdV)).add
        (Complex.imCLM.continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn hfdV))
      exact ((hdivV.sub (hV_sm.continuousOn.norm.pow 2)).mono hv_sub).mul
        (hv_sm.continuous.pow 2).continuousOn
    have hK : IntegrableOn (fun z => (divC V z - ‖V z‖ ^ 2) * (v z) ^ 2) (tsupport v) volume :=
      hcont_K.integrableOn_compact hv_supp
    have hdiff : IntegrableOn (fun z => (divC V z - ‖V z‖ ^ 2) * (v z) ^ 2)
        (ball 0 1 \ tsupport v) volume := by
      refine (integrableOn_zero : IntegrableOn (fun _ : ℂ => (0 : ℝ)) _ volume).congr_fun
        (fun z hz => ?_) (measurableSet_ball.diff (isClosed_tsupport v).measurableSet)
      simp [image_eq_zero_of_notMem_tsupport hz.2]
    have hunion := hK.union hdiff
    rwa [Set.union_sdiff_cancel hv_sub] at hunion
  have hint_grad : IntegrableOn (gradNormSqReal v) (ball 0 1) volume := by
    have hcont := continuous_gradNormSqReal hv_sm
    have hsupp : HasCompactSupport (gradNormSqReal v) :=
      HasCompactSupport.of_support_subset_isCompact hv_supp fun z hz => by
        by_contra hnot; exact hz (gradNormSqReal_eq_zero_of_notMem_tsupport hnot)
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hint_divF : IntegrableOn (divC F) (ball 0 1) volume := by
    have hfd : Continuous (fderiv ℝ F) := hF_sm.continuous_fderiv (by simp)
    have hcont : Continuous (divC F) :=
      (Complex.reCLM.continuous.comp ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hfd)).add
      (Complex.imCLM.continuous.comp ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hfd))
    have hsupp : HasCompactSupport (divC F) :=
      HasCompactSupport.of_support_subset_isCompact hv_supp fun z hz => by
        by_contra hnot
        have hopen : IsOpen (tsupport v)ᶜ := (isClosed_tsupport v).isOpen_compl
        have hev : F =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
          filter_upwards [hopen.mem_nhds hnot] with w hw; exact hF_zero w hw
        have h0 : fderiv ℝ F z = 0 := by simpa using hev.fderiv_eq
        exact hz (by simp [divC, h0])
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hint_rhs : IntegrableOn (fun z => gradNormSqReal v z + divC F z) (ball 0 1) volume :=
    hint_grad.add hint_divF
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_ball hpt
  rw [integral_add hint_grad hint_divF, hdiv_zero, add_zero] at hmono
  exact hmono

/-! ### Part 3: Conformal Transfer and Real/Complex Theorem 1.1 -/

/-- Jacobian determinant of a holomorphic map `Φ : ℂ → ℂ` viewed as an `ℝ`-linear map is `‖Φ'(z)‖²`. -/
lemma abs_det_fderiv_holo {Φ : ℂ → ℂ} {z : ℂ} (hΦ : DifferentiableAt ℂ Φ z) :
    |(fderiv ℝ Φ z).toLinearMap.det| = ‖deriv Φ z‖ ^ 2 := by
  have hmul : (fderiv ℝ Φ z).toLinearMap = LinearMap.mulLeft ℝ (deriv Φ z) := by
    ext v
    change fderiv ℝ Φ z v = deriv Φ z * v
    rw [fderiv_real_of_holo_apply hΦ v, mul_comm]
  rw [hmul]
  -- Compute determinant in the `ℝ`-basis `(1, I)` of `ℂ`:
  let b : Module.Basis (Fin 2) ℝ ℂ := Complex.basisOneI
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (LinearMap.mulLeft ℝ (deriv Φ z)) =
      !![(deriv Φ z).re, -(deriv Φ z).im; (deriv Φ z).im, (deriv Φ z).re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [hmat, Matrix.det_fin_two, Complex.sq_norm, Complex.normSq_apply]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hnn : 0 ≤ (deriv Φ z).re * (deriv Φ z).re - -(deriv Φ z).im * (deriv Φ z).im := by
    nlinarith [sq_nonneg (deriv Φ z).re, sq_nonneg (deriv Φ z).im]
  rw [abs_of_nonneg hnn]
  ring

/-- Real-valued version of Theorem 1.1: for `f : ℂ → ℝ` in `C_c^∞(Ω)`,
`(3 / 40) ∫_Ω f(w)² / δ(w)² dA ≤ ∫_Ω |∇f(w)|² dA`. -/
theorem theorem_1_1_real {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hΩ_proper : Ω ≠ Set.univ)
    {f : ℂ → ℝ} (hf_sm : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) (hf_sub : tsupport f ⊆ Ω) :
    (3 / 40 : ℝ) * ∫ w in Ω, (f w) ^ 2 / (boundaryDist Ω w) ^ 2 ≤
      ∫ w in Ω, gradNormSqReal f w := by
  classical
  obtain ⟨φ, Φ, hφ_diff, hΦ_diff, hφ_bij, hΦ_bij, hΦφ, hφΦ, _, hΦ'⟩ :=
    exists_riemann_map hΩ_open hΩ_sc hΩ_proper
  -- Pull back `f` to `v ∈ C_c^∞(𝔻)`!
  let K : Set ℂ := φ '' tsupport f
  have hK_compact : IsCompact K := hf_supp.image_of_continuousOn (hφ_diff.continuousOn.mono hf_sub)
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hφ_bij.mapsTo (hf_sub hw)
  let v : ℂ → ℝ := fun z => if z ∈ ball (0 : ℂ) 1 then f (Φ z) else 0
  have hv_zero_outside_K : ∀ z ∉ K, v z = 0 := by
    intro z hz
    by_cases hball : z ∈ ball (0 : ℂ) 1
    · simp only [v, hball, ↓reduceIte]
      have hnot : Φ z ∉ tsupport f := by
        intro hmem
        apply hz
        exact ⟨Φ z, hmem, hφΦ z hball⟩
      exact image_eq_zero_of_notMem_tsupport hnot
    · simp only [v, hball, ↓reduceIte]
  have hv_supp_sub : tsupport v ⊆ K :=
    closure_minimal (fun z hz => by by_contra hnot; exact hz (hv_zero_outside_K z hnot)) hK_compact.isClosed
  have hv_supp : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact hK_compact (subset_tsupport v |>.trans hv_supp_sub)
  have hv_sub : tsupport v ⊆ ball (0 : ℂ) 1 := hv_supp_sub.trans hK_sub
  have hv_sm : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · have hΦ_sm : ContDiffAt ℝ ∞ Φ z :=
        (((hΦ_diff.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn).contDiffAt
          (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
      have hev : v =ᶠ[𝓝 z] f ∘ Φ := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        simp only [v, hw, ↓reduceIte, Function.comp_apply]
      exact (hf_sm.contDiffAt.comp z hΦ_sm).congr_of_eventuallyEq hev
    · have hnot : z ∉ K := fun h => hz (hK_sub h)
      have hev : v =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hnot] with w hw
        exact hv_zero_outside_K w hw
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Change of variables under `Φ : ball 0 1 → Ω`:
  have hΦ_fderiv : ∀ z ∈ ball (0 : ℂ) 1, HasFDerivWithinAt Φ (fderiv ℝ Φ z) (ball 0 1) z :=
    fun z hz => ((hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have h_dirichlet :
      ∫ w in Ω, gradNormSqReal f w = ∫ z in ball (0 : ℂ) 1, gradNormSqReal v z := by
    rw [← hΦ_bij.image_eq,
      MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
        hΦ_fderiv hΦ_bij.injOn]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hΦz : DifferentiableAt ℂ Φ z := hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hfz : DifferentiableAt ℝ f (Φ z) := (hf_sm.differentiable (by simp)).differentiableAt
    have hev : v =ᶠ[𝓝 z] f ∘ Φ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp only [v, hw, ↓reduceIte, Function.comp_apply]
    rw [abs_det_fderiv_holo hΦz, smul_eq_mul, ← sq_norm_gradC, ← sq_norm_gradC,
      gradC_congr hev, gradC_comp_holo hΦz hfz, norm_mul, norm_star, mul_pow]
  have h_weighted :
      ∫ w in Ω, (f w) ^ 2 / (boundaryDist Ω w) ^ 2 =
        ∫ z in ball (0 : ℂ) 1, (‖deriv Φ z‖ ^ 2 / (boundaryDist Ω (Φ z)) ^ 2) * (v z) ^ 2 := by
    rw [← hΦ_bij.image_eq,
      MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
        hΦ_fderiv hΦ_bij.injOn]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hΦz : DifferentiableAt ℂ Φ z := hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [abs_det_fderiv_holo hΦz, smul_eq_mul]
    simp only [v, hz, ↓reduceIte]
    ring
  -- Apply IBP with `V = V_disk Φ` and pointwise bound (2.1)!
  have ⟨hV_sm, _, _, _⟩ := contDiffOn_V_disk hΦ_diff hΦ'
  have hibp := hardy_ibp_on_unitBall hv_sm hv_supp hv_sub hV_sm
  -- Integrability for monotonicity of the weighted integral
  have hint_lhs : IntegrableOn
      (fun z => (3 / 40 : ℝ) * ((‖deriv Φ z‖ ^ 2 / (boundaryDist Ω (Φ z)) ^ 2) * (v z) ^ 2))
      (ball 0 1) volume := by
    have hcont_K : ContinuousOn
        (fun z => (3 / 40 : ℝ) * ((‖deriv Φ z‖ ^ 2 / (boundaryDist Ω (Φ z)) ^ 2) * (v z) ^ 2))
        (tsupport v) := by
      have hdΦ_cont : ContinuousOn (deriv Φ) (ball 0 1) :=
        (hΦ_diff.analyticOnNhd isOpen_ball).deriv.continuousOn
      have hbd_cont : ContinuousOn (fun z => boundaryDist Ω (Φ z)) (ball 0 1) :=
        (Metric.continuous_infDist_pt (frontier Ω)).comp_continuousOn hΦ_diff.continuousOn
      have hdiv : ContinuousOn (fun z => ‖deriv Φ z‖ ^ 2 / (boundaryDist Ω (Φ z)) ^ 2) (ball 0 1) :=
        (hdΦ_cont.norm.pow 2).div (hbd_cont.pow 2) fun z hz =>
          pow_ne_zero 2 (boundaryDist_pos hΩ_open hΩ_sc hΩ_proper (hΦ_bij.mapsTo hz)).ne'
      exact continuousOn_const.mul ((hdiv.mono hv_sub).mul (hv_sm.continuous.pow 2).continuousOn)
    have hK_int : IntegrableOn
        (fun z => (3 / 40 : ℝ) * ((‖deriv Φ z‖ ^ 2 / (boundaryDist Ω (Φ z)) ^ 2) * (v z) ^ 2))
        (tsupport v) volume := hcont_K.integrableOn_compact hv_supp
    have hdiff : IntegrableOn
        (fun z => (3 / 40 : ℝ) * ((‖deriv Φ z‖ ^ 2 / (boundaryDist Ω (Φ z)) ^ 2) * (v z) ^ 2))
        (ball 0 1 \ tsupport v) volume := by
      refine (integrableOn_zero : IntegrableOn (fun _ : ℂ => (0 : ℝ)) _ volume).congr_fun
        (fun z hz => ?_) (measurableSet_ball.diff (isClosed_tsupport v).measurableSet)
      simp [image_eq_zero_of_notMem_tsupport hz.2]
    have hunion := hK_int.union hdiff
    rwa [Set.union_sdiff_cancel hv_sub] at hunion
  have hint_rhs : IntegrableOn (fun z => (divC (V_disk Φ) z - ‖V_disk Φ z‖ ^ 2) * (v z) ^ 2)
      (ball 0 1) volume := by
    have hcont_K : ContinuousOn
        (fun z => (divC (V_disk Φ) z - ‖V_disk Φ z‖ ^ 2) * (v z) ^ 2) (tsupport v) := by
      have hfdV : ContinuousOn (fderiv ℝ (V_disk Φ)) (ball 0 1) :=
        hV_sm.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
      have hdivV : ContinuousOn (divC (V_disk Φ)) (ball 0 1) :=
        (Complex.reCLM.continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hfdV)).add
        (Complex.imCLM.continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn hfdV))
      exact ((hdivV.sub (hV_sm.continuousOn.norm.pow 2)).mono hv_sub).mul
        (hv_sm.continuous.pow 2).continuousOn
    have hK_int : IntegrableOn
        (fun z => (divC (V_disk Φ) z - ‖V_disk Φ z‖ ^ 2) * (v z) ^ 2)
        (tsupport v) volume := hcont_K.integrableOn_compact hv_supp
    have hdiff : IntegrableOn (fun z => (divC (V_disk Φ) z - ‖V_disk Φ z‖ ^ 2) * (v z) ^ 2)
        (ball 0 1 \ tsupport v) volume := by
      refine (integrableOn_zero : IntegrableOn (fun _ : ℂ => (0 : ℝ)) _ volume).congr_fun
        (fun z hz => ?_) (measurableSet_ball.diff (isClosed_tsupport v).measurableSet)
      simp [image_eq_zero_of_notMem_tsupport hz.2]
    have hunion := hK_int.union hdiff
    rwa [Set.union_sdiff_cancel hv_sub] at hunion
  have hmono :
      ∫ z in ball (0 : ℂ) 1, (3 / 40 : ℝ) * ((‖deriv Φ z‖ ^ 2 / (boundaryDist Ω (Φ z)) ^ 2) * (v z) ^ 2) ≤
        ∫ z in ball (0 : ℂ) 1, (divC (V_disk Φ) z - ‖V_disk Φ z‖ ^ 2) * (v z) ^ 2 := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_ball fun z hz => ?_
    have hpt := pointwise_V_disk_bound hΩ_open hΩ_sc hΩ_proper hΦ_diff hΦ_bij hΦ' hz
    have hv2_nn : 0 ≤ (v z) ^ 2 := sq_nonneg _
    nlinarith
  rw [h_dirichlet, h_weighted, ← integral_const_mul]
  exact hmono.trans hibp

/-- Proof of **Theorem 1.1** for complex-valued `u ∈ C_c^∞(Ω)` via real and imaginary parts. -/
theorem theorem_1_1_proof {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hΩ_proper : Ω ≠ Set.univ)
    {u : ℂ → ℂ} (hu_smooth : ContDiff ℝ ∞ u)
    (hu_supp : HasCompactSupport u) (hu_sub : tsupport u ⊆ Ω) :
    (3 / 40 : ℝ) * ∫ w in Ω, ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2 ≤
      ∫ w in Ω, gradNormSq u w := by
  let ure : ℂ → ℝ := fun w => (u w).re
  let uim : ℂ → ℝ := fun w => (u w).im
  have hre_sm : ContDiff ℝ ∞ ure := Complex.reCLM.contDiff.comp hu_smooth
  have him_sm : ContDiff ℝ ∞ uim := Complex.imCLM.contDiff.comp hu_smooth
  have hre_sub_ts : tsupport ure ⊆ tsupport u := tsupport_comp_subset Complex.zero_re u
  have him_sub_ts : tsupport uim ⊆ tsupport u := tsupport_comp_subset Complex.zero_im u
  have hre_supp : HasCompactSupport ure :=
    HasCompactSupport.of_support_subset_isCompact hu_supp ((subset_tsupport ure).trans hre_sub_ts)
  have him_supp : HasCompactSupport uim :=
    HasCompactSupport.of_support_subset_isCompact hu_supp ((subset_tsupport uim).trans him_sub_ts)
  have hre := theorem_1_1_real hΩ_open hΩ_sc hΩ_proper hre_sm hre_supp (hre_sub_ts.trans hu_sub)
  have him := theorem_1_1_real hΩ_open hΩ_sc hΩ_proper him_sm him_supp (him_sub_ts.trans hu_sub)
  have hint_w_re : IntegrableOn (fun w => (ure w) ^ 2 / (boundaryDist Ω w) ^ 2) Ω volume := by
    have h1 := (integrableOn_hardy_terms hΩ_open hΩ_sc hΩ_proper
      (Complex.ofRealCLM.contDiff.comp hre_sm)
      (HasCompactSupport.of_support_subset_isCompact hre_supp fun w hw => by
        by_contra hnot; exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot]))
      ((tsupport_comp_subset (by simp : Complex.ofRealCLM 0 = 0) ure).trans (hre_sub_ts.trans hu_sub))).1
    refine h1.congr_fun (fun w _ => ?_) hΩ_open.measurableSet
    simp [Complex.norm_real, sq_abs]
  have hint_w_im : IntegrableOn (fun w => (uim w) ^ 2 / (boundaryDist Ω w) ^ 2) Ω volume := by
    have h1 := (integrableOn_hardy_terms hΩ_open hΩ_sc hΩ_proper
      (Complex.ofRealCLM.contDiff.comp him_sm)
      (HasCompactSupport.of_support_subset_isCompact him_supp fun w hw => by
        by_contra hnot; exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot]))
      ((tsupport_comp_subset (by simp : Complex.ofRealCLM 0 = 0) uim).trans (him_sub_ts.trans hu_sub))).1
    refine h1.congr_fun (fun w _ => ?_) hΩ_open.measurableSet
    simp [Complex.norm_real, sq_abs]
  have hint_g_re : IntegrableOn (gradNormSqReal ure) Ω volume :=
    ((continuous_gradNormSqReal hre_sm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hre_supp fun w hw => by
        by_contra hnot; exact hw (gradNormSqReal_eq_zero_of_notMem_tsupport hnot))).integrableOn
  have hint_g_im : IntegrableOn (gradNormSqReal uim) Ω volume :=
    ((continuous_gradNormSqReal him_sm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact him_supp fun w hw => by
        by_contra hnot; exact hw (gradNormSqReal_eq_zero_of_notMem_tsupport hnot))).integrableOn
  have hnorm_split : (fun w => ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2) =
      fun w => (ure w) ^ 2 / (boundaryDist Ω w) ^ 2 + (uim w) ^ 2 / (boundaryDist Ω w) ^ 2 := by
    funext w
    rw [Complex.sq_norm, Complex.normSq_apply, add_div]
    simp [ure, uim, sq]
  have hgrad_split : gradNormSq u = fun w => gradNormSqReal ure w + gradNormSqReal uim w := rfl
  rw [hnorm_split, hgrad_split, integral_add hint_w_re hint_w_im, integral_add hint_g_re hint_g_im]
  linarith

/-! ### Part 4. The Fatou step for the remark after Theorem 1.1 -/

/-- Fatou's lemma gives integrability and the bound from the assumed sequence and energy limit. -/
theorem theorem_1_1_sobolev_proof {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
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
  let μ := volume.restrict Ω
  let f : ℂ → ℝ := fun w => ‖u w‖ ^ 2 / (boundaryDist Ω w) ^ 2
  let fn : ℕ → ℂ → ℝ := fun n w => ‖uSeq n w‖ ^ 2 / (boundaryDist Ω w) ^ 2
  have hf_nn : ∀ w, 0 ≤ f w := fun w => by positivity
  have hfn_nn : ∀ n w, 0 ≤ fn n w := fun n w => by positivity
  have hf_meas : AEStronglyMeasurable f μ := by
    have hbd : Continuous (boundaryDist Ω) := Metric.continuous_infDist_pt (frontier Ω)
    have hmul : AEStronglyMeasurable (fun w => ‖u w‖ ^ 2 * ((boundaryDist Ω w) ^ 2)⁻¹) μ :=
      (hu_meas.norm.pow 2).mul ((hbd.measurable.pow_const 2).inv.aestronglyMeasurable)
    simpa [f, div_eq_mul_inv] using hmul
  have hfn_int : ∀ n, Integrable (fn n) μ := fun n =>
    (integrableOn_hardy_terms hΩ_open hΩ_sc hΩ_proper (hseq_smooth n) (hseq_supp n) (hseq_sub n)).1
  have hfn_meas : ∀ n, AEMeasurable (fun w => ENNReal.ofReal (fn n w)) μ := fun n =>
    (hfn_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hbound_n : ∀ n, (3 / 40 : ℝ) * ∫ w, fn n w ∂μ ≤ ∫ w in Ω, gradNormSq (uSeq n) w := fun n =>
    theorem_1_1_proof hΩ_open hΩ_sc hΩ_proper (hseq_smooth n) (hseq_supp n) (hseq_sub n)
  have hE_nn : 0 ≤ E := by
    refine ge_of_tendsto' hE_tendsto fun n => ?_
    exact setIntegral_nonneg hΩ_open.measurableSet fun w _ => by
      dsimp only [gradNormSq, gradNormSqReal]; positivity
  -- Pointwise a.e. convergence `ENNReal.ofReal (fn n w) → ENNReal.ofReal (f w)`
  have hlim_ae : ∀ᵐ w ∂μ,
      ENNReal.ofReal (f w) = Filter.liminf (fun n => ENNReal.ofReal (fn n w)) Filter.atTop := by
    filter_upwards [hseq_ae] with w hw
    have hfn_t : Tendsto (fun n => fn n w) atTop (nhds (f w)) :=
      ((hw.norm.pow 2).div_const ((boundaryDist Ω w) ^ 2))
    exact (ENNReal.continuous_ofReal.tendsto (f w) |>.comp hfn_t).liminf_eq.symm
  -- Fatou's lemma: `∫⁻ f ≤ liminf ∫⁻ fn ≤ ofReal ((40/3) * E)`
  have hfatou : ∫⁻ w, ENNReal.ofReal (f w) ∂μ ≤ ENNReal.ofReal ((40 / 3 : ℝ) * E) := by
    calc ∫⁻ w, ENNReal.ofReal (f w) ∂μ
        = ∫⁻ w, Filter.liminf (fun n => ENNReal.ofReal (fn n w)) Filter.atTop ∂μ :=
          lintegral_congr_ae hlim_ae
      _ ≤ Filter.liminf (fun n => ∫⁻ w, ENNReal.ofReal (fn n w) ∂μ) Filter.atTop :=
          MeasureTheory.lintegral_liminf_le' hfn_meas
      _ ≤ Filter.liminf (fun n => ENNReal.ofReal ((40 / 3 : ℝ) * ∫ w in Ω, gradNormSq (uSeq n) w)) Filter.atTop := by
          refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hfn_int n) (Eventually.of_forall (hfn_nn n))]
          exact ENNReal.ofReal_le_ofReal (by linarith [hbound_n n])
      _ = ENNReal.ofReal ((40 / 3 : ℝ) * E) :=
          (ENNReal.continuous_ofReal.tendsto _ |>.comp (hE_tendsto.const_mul (40 / 3 : ℝ))).liminf_eq
  have hfin : HasFiniteIntegral f μ := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nn)]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hint : Integrable f μ := ⟨hf_meas, hfin⟩
  have hle : (3 / 40 : ℝ) * ∫ w, f w ∂μ ≤ E := by
    have h1 := hfatou
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf_nn)] at h1
    have h2 : ∫ w, f w ∂μ ≤ (40 / 3 : ℝ) * E :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    linarith
  exact ⟨hint, hle⟩

end PlanarHardy.Proofs
