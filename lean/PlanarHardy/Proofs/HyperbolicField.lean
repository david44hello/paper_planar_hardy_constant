-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PlanarHardy.Proofs.AlgebraicCore
public import PlanarHardy.Proofs.OmittedValue

@[expose] public section

/-!
# Sections 2 & 4: Hyperbolic Vector Field on the Unit Disc and Pointwise Bound (2.1)

Works directly on the open unit disc `𝔻 = Metric.ball (0 : ℂ) 1` equipped with the conformal
representation `Φ : 𝔻 → Ω`. Because 2D gradient, divergence, and squared norm transform
conformally under biholomorphisms, the hyperbolic vector fields `X, W, U, V` of Sections 2 and 4
pull back to explicit smooth planar fields `X_disk, W_disk, U_disk, V_disk : ℂ → ℂ` on `𝔻`
satisfying:
1. `ContDiffOn ℝ ∞ (V_disk Φ) (ball 0 1)` (in particular `C^1` on `𝔻`),
2. Pointwise divergence inequality (2.1) at every `z₀ ∈ 𝔻`:
   `(3 / 40) * ‖deriv Φ z₀‖² / (boundaryDist Ω (Φ z₀))² ≤ divC (V_disk Φ) z₀ - ‖V_disk Φ z₀‖²`.
-/

namespace PlanarHardy.Proofs

open Complex Filter Metric Set Topology
open scoped ContDiff Topology

/-! ### Part 1: 2D Planar Vector Calculus (`gradC`, `divC`, `dotC`) -/

/-- Euclidean gradient of `f : ℂ → ℝ` represented as a complex number `∂_x f + i ∂_y f`. -/
noncomputable def gradC (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((fderiv ℝ f z 1 : ℝ) : ℂ) + ((fderiv ℝ f z Complex.I : ℝ) : ℂ) * Complex.I

/-- Euclidean divergence of a planar vector field `F : ℂ → ℂ` (`∂_x F_1 + ∂_y F_2`). -/
noncomputable def divC (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ F z 1).re + (fderiv ℝ F z Complex.I).im

/-- Standard Euclidean inner product on `ℂ ≅ ℝ²`. -/
def dotC (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

@[simp] lemma gradC_re (f : ℂ → ℝ) (z : ℂ) : (gradC f z).re = fderiv ℝ f z 1 := by
  simp [gradC]

@[simp] lemma gradC_im (f : ℂ → ℝ) (z : ℂ) : (gradC f z).im = fderiv ℝ f z Complex.I := by
  simp [gradC]

lemma sq_norm_gradC (f : ℂ → ℝ) (z : ℂ) : ‖gradC f z‖ ^ 2 = gradNormSqReal f z := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [gradC, gradNormSqReal, sq]

lemma dotC_comm (u v : ℂ) : dotC u v = dotC v u := by simp [dotC]; ring

lemma dotC_self (u : ℂ) : dotC u u = ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, dotC]

lemma abs_dotC_le (u v : ℂ) : |dotC u v| ≤ ‖u‖ * ‖v‖ := by
  have hsq : (dotC u v) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, dotC]
    nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
  have hnn : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  exact abs_le_of_sq_le_sq hsq hnn

lemma neg_norm_mul_le_dotC (u v : ℂ) : -(‖u‖ * ‖v‖) ≤ dotC u v :=
  (abs_le.mp (abs_dotC_le u v)).1

lemma divC_add {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    divC (fun w => F w + G w) z = divC F z + divC G z := by
  have h := (hF.hasFDerivAt.fun_add hG.hasFDerivAt).fderiv
  simp [divC, h]; ring

lemma divC_sub {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    divC (fun w => F w - G w) z = divC F z - divC G z := by
  have h := (hF.hasFDerivAt.fun_sub hG.hasFDerivAt).fderiv
  simp [divC, h]; ring

lemma divC_real_const_mul {F : ℂ → ℂ} {z : ℂ} (c : ℝ) (hF : DifferentiableAt ℝ F z) :
    divC (fun w => (c : ℂ) * F w) z = c * divC F z := by
  have h : HasFDerivAt (fun w => (c : ℂ) * F w) (c • fderiv ℝ F z) z := by
    have h1 : HasFDerivAt (fun w => c • F w) (c • fderiv ℝ F z) z :=
      hF.hasFDerivAt.const_smul c
    simpa [Complex.real_smul] using h1
  simp [divC, h.fderiv, Complex.real_smul]; ring

lemma divC_real_mul {s : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hs : DifferentiableAt ℝ s z) (hF : DifferentiableAt ℝ F z) :
    divC (fun w => (s w : ℂ) * F w) z = s z * divC F z + dotC (gradC s z) (F z) := by
  have h : HasFDerivAt (fun w => (s w : ℂ) * F w)
      (s z • fderiv ℝ F z + (fderiv ℝ s z).smulRight (F z)) z := by
    have h1 : HasFDerivAt (fun w => s w • F w)
        (s z • fderiv ℝ F z + (fderiv ℝ s z).smulRight (F z)) z :=
      hs.hasFDerivAt.smul hF.hasFDerivAt
    simpa [Complex.real_smul] using h1
  simp [divC, h.fderiv, Complex.real_smul, dotC, gradC]; ring

lemma divC_congr {F G : ℂ → ℂ} {z : ℂ} (h : F =ᶠ[𝓝 z] G) : divC F z = divC G z := by
  simp only [divC, h.fderiv_eq]

lemma gradC_congr {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : gradC f z = gradC g z := by
  simp only [gradC, h.fderiv_eq]

lemma gradC_add {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    gradC (fun w => f w + g w) z = gradC f z + gradC g z := by
  have h := (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv
  apply Complex.ext <;> simp [gradC, h]

lemma gradC_sub {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    gradC (fun w => f w - g w) z = gradC f z - gradC g z := by
  have h := (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv
  apply Complex.ext <;> simp [gradC, h]

lemma gradC_const_sub {f : ℂ → ℝ} {z : ℂ} (c : ℝ) (hf : DifferentiableAt ℝ f z) :
    gradC (fun w => c - f w) z = -gradC f z := by
  have h := ((hasFDerivAt_const c z).fun_sub hf.hasFDerivAt).fderiv
  apply Complex.ext <;> simp [gradC, h]

/-! ### Part 2: Cauchy–Riemann and Conformal Covariance -/

lemma fderiv_real_of_holo {M : ℂ → ℂ} {w : ℂ} (hM : DifferentiableAt ℂ M w) :
    fderiv ℝ M w 1 = deriv M w ∧ fderiv ℝ M w Complex.I = Complex.I * deriv M w := by
  have h := (hM.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  constructor
  · simp [h]
  · simp [h]

lemma fderiv_real_of_holo_apply {M : ℂ → ℂ} {w : ℂ} (hM : DifferentiableAt ℂ M w) (v : ℂ) :
    fderiv ℝ M w v = v * deriv M w := by
  have h := (hM.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  simp [h]

lemma gradC_re_holo {ψ : ℂ → ℂ} {z : ℂ} (hψ : DifferentiableAt ℂ ψ z) :
    gradC (fun w => (ψ w).re) z = star (deriv ψ z) := by
  have hd : HasFDerivAt (fun w => (ψ w).re) (Complex.reCLM.comp (fderiv ℝ ψ z)) z :=
    Complex.reCLM.hasFDerivAt.comp z (hψ.restrictScalars ℝ).hasFDerivAt
  have ⟨h1, hI⟩ := fderiv_real_of_holo hψ
  apply Complex.ext
  · simp [gradC, hd.fderiv, h1]
  · simp [gradC, hd.fderiv, hI]

lemma divC_anti_holo {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    divC (fun w => star (f w)) z = 0 := by
  have hd : HasFDerivAt (Complex.conjCLE ∘ f)
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    Complex.conjCLE.hasFDerivAt.comp z (hf.restrictScalars ℝ).hasFDerivAt
  have ⟨h1, hI⟩ := fderiv_real_of_holo hf
  change divC (Complex.conjCLE ∘ f) z = 0
  rw [divC, hd.fderiv]
  simp [h1, hI]

lemma gradC_comp_holo {M : ℂ → ℂ} {f : ℂ → ℝ} {w : ℂ}
    (hM : DifferentiableAt ℂ M w) (hf : DifferentiableAt ℝ f (M w)) :
    gradC (f ∘ M) w = star (deriv M w) * gradC f (M w) := by
  have hcomp : HasFDerivAt (f ∘ M) ((fderiv ℝ f (M w)).comp (fderiv ℝ M w)) w :=
    hf.hasFDerivAt.comp w (hM.restrictScalars ℝ).hasFDerivAt
  have ⟨h1, hI⟩ := fderiv_real_of_holo hM
  set a : ℝ := (deriv M w).re
  set b : ℝ := (deriv M w).im
  have hM1 : deriv M w = a • (1 : ℂ) + b • Complex.I := by
    apply Complex.ext <;> simp [a, b]
  have hMI : Complex.I * deriv M w = (-b) • (1 : ℂ) + a • Complex.I := by
    apply Complex.ext <;> simp [a, b]
  have hv1 : fderiv ℝ (f ∘ M) w 1 = a * fderiv ℝ f (M w) 1 + b * fderiv ℝ f (M w) Complex.I := by
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, h1, hM1, map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  have hvI : fderiv ℝ (f ∘ M) w Complex.I =
      -b * fderiv ℝ f (M w) 1 + a * fderiv ℝ f (M w) Complex.I := by
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hI, hMI, map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  apply Complex.ext
  · simp [gradC, hv1, a, b]
  · simp [gradC, hvI, a, b]; ring

/-- Conformal covariance of 2D divergence: if `M` is holomorphic near `w` and `F` is `ℝ`-differentiable
at `M w`, then `divC (ζ ↦ star (deriv M ζ) * F (M ζ)) w = ‖deriv M w‖² * divC F (M w)`. -/
theorem divC_pullback_holo {U : Set ℂ} (hU : IsOpen U) {M F : ℂ → ℂ} {w : ℂ} (hw : w ∈ U)
    (hM : DifferentiableOn ℂ M U) (hF : DifferentiableAt ℝ F (M w)) :
    divC (fun ζ => star (deriv M ζ) * F (M ζ)) w = ‖deriv M w‖ ^ 2 * divC F (M w) := by
  have hMw : DifferentiableAt ℂ M w := hM.differentiableAt (hU.mem_nhds hw)
  have hdMw : DifferentiableAt ℂ (deriv M) w :=
    (hM.analyticOnNhd hU).deriv.differentiableOn.differentiableAt (hU.mem_nhds hw)
  let G : ℂ → ℂ := fun ζ => star (deriv M ζ)
  let H : ℂ → ℂ := fun ζ => F (M ζ)
  have hG : HasFDerivAt G (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (deriv M) w)) w :=
    Complex.conjCLE.hasFDerivAt.comp w (hdMw.restrictScalars ℝ).hasFDerivAt
  have hH : HasFDerivAt H ((fderiv ℝ F (M w)).comp (fderiv ℝ M w)) w :=
    hF.hasFDerivAt.comp w (hMw.restrictScalars ℝ).hasFDerivAt
  have hmul : HasFDerivAt (fun ζ => G ζ * H ζ)
      ((fderiv ℝ G w).smulRight (H w) + G w • fderiv ℝ H w) w := by
    have h1 := hG.fun_mul hH
    rw [← hG.fderiv, ← hH.fderiv] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp [mul_comm, smul_eq_mul, add_comm]
  have ⟨hdM1, hdMI⟩ := fderiv_real_of_holo hdMw
  have ⟨hM1, hMI⟩ := fderiv_real_of_holo hMw
  set a : ℝ := (deriv M w).re
  set b : ℝ := (deriv M w).im
  have hM1' : deriv M w = a • (1 : ℂ) + b • Complex.I := by apply Complex.ext <;> simp [a, b]
  have hMI' : Complex.I * deriv M w = (-b) • (1 : ℂ) + a • Complex.I := by
    apply Complex.ext <;> simp [a, b]
  have hG1 : fderiv ℝ G w 1 = star (deriv (deriv M) w) := by simp [hG.fderiv, hdM1]
  have hGI : fderiv ℝ G w Complex.I = -Complex.I * star (deriv (deriv M) w) := by
    simp [hG.fderiv, hdMI]
  have hH1 : fderiv ℝ H w 1 = a • fderiv ℝ F (M w) 1 + b • fderiv ℝ F (M w) Complex.I := by
    rw [hH.fderiv, ContinuousLinearMap.comp_apply, hM1, hM1', map_add, map_smul, map_smul]
  have hHI : fderiv ℝ H w Complex.I =
      (-b) • fderiv ℝ F (M w) 1 + a • fderiv ℝ F (M w) Complex.I := by
    rw [hH.fderiv, ContinuousLinearMap.comp_apply, hMI, hMI', map_add, map_smul, map_smul]
  have hdiv_eq : divC (fun ζ => G ζ * H ζ) w =
      (fderiv ℝ G w 1 * H w + G w * fderiv ℝ H w 1).re +
      (fderiv ℝ G w Complex.I * H w + G w * fderiv ℝ H w Complex.I).im := by
    simp [divC, hmul.fderiv, smul_eq_mul]
  rw [show (fun ζ => star (deriv M ζ) * F (M ζ)) = fun ζ => G ζ * H ζ from rfl, hdiv_eq,
    hG1, hGI, hH1, hHI]
  rw [Complex.sq_norm, Complex.normSq_apply, divC]
  simp only [G, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, a, b]
  ring

/-! ### Part 3: The Global Base Field `X_disk` on `𝔻` -/

/-- Explicit rational formula for the pullback of `X = -∇ log √y` to the unit disc `𝔻`:
`X_disk z = z / (1 - ‖z‖²) - (1 - conj z)⁻¹ = (z - 1) / ((1 - ‖z‖²)(1 - conj z))`. -/
noncomputable def X_disk (z : ℂ) : ℂ :=
  (((1 - ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * z - (1 - star z)⁻¹

lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

lemma one_sub_star_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - star z ≠ 0 := by
  intro h0
  have h1 : star z = 1 := (sub_eq_zero.mp h0).symm
  have h2 : ‖z‖ = 1 := by
    have := congrArg (fun w : ℂ => ‖w‖) h1
    simpa using this
  have h3 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  linarith

lemma X_disk_eq_div {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    X_disk z = (z - 1) / (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - star z)) := by
  have h1 : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_sub_norm_sq_pos hz).ne'
  have h2 : 1 - star z ≠ 0 := one_sub_star_ne_zero hz
  have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  dsimp only [X_disk]
  rw [Complex.ofReal_inv]
  field_simp [h1, h2]
  push_cast at hzz ⊢
  linear_combination -hzz

lemma norm_X_disk {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖X_disk z‖ = 1 / (1 - ‖z‖ ^ 2) := by
  rw [X_disk_eq_div hz, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (one_sub_norm_sq_pos hz).le]
  have hnorm_eq : ‖z - 1‖ = ‖1 - star z‖ := by
    have h : star (z - 1) = -(1 - star z) := by simp
    rw [← norm_star (z - 1), h, norm_neg]
  rw [hnorm_eq]
  have hnz : ‖1 - star z‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_star_ne_zero hz)
  field_simp [hnz]

lemma gradC_norm_sq (z : ℂ) : gradC (fun w : ℂ => ‖w‖ ^ 2) z = 2 * z := by
  have h1 : (fun w : ℂ => ‖w‖ ^ 2) = fun w => w.re * w.re + w.im * w.im := by
    funext w; rw [Complex.sq_norm, Complex.normSq_apply]
  have hd : HasFDerivAt (fun w : ℂ => w.re * w.re + w.im * w.im)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    have ha : HasFDerivAt (fun w : ℂ => w.re * w.re) (z.re • Complex.reCLM + z.re • Complex.reCLM) z :=
      Complex.reCLM.hasFDerivAt.fun_mul Complex.reCLM.hasFDerivAt
    have hb : HasFDerivAt (fun w : ℂ => w.im * w.im) (z.im • Complex.imCLM + z.im • Complex.imCLM) z :=
      Complex.imCLM.hasFDerivAt.fun_mul Complex.imCLM.hasFDerivAt
    refine (ha.fun_add hb).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  rw [h1]
  apply Complex.ext <;> simp [gradC, hd.fderiv] <;> ring

lemma divC_X_disk {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    divC X_disk z = 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hpos := one_sub_norm_sq_pos hz
  have hs_diff : DifferentiableAt ℝ (fun w : ℂ => (1 - ‖w‖ ^ 2)⁻¹) z := by
    have hnorm2 : DifferentiableAt ℝ (fun w : ℂ => ‖w‖ ^ 2) z := by
      have : (fun w : ℂ => ‖w‖ ^ 2) = fun w => w.re ^ 2 + w.im ^ 2 := by
        funext w; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [this]
      exact (Complex.reCLM.differentiableAt.pow 2).fun_add (Complex.imCLM.differentiableAt.pow 2)
    exact ((differentiableAt_const (1 : ℝ)).fun_sub hnorm2).inv hpos.ne'
  have h1_diff : DifferentiableAt ℝ (fun w : ℂ => (((1 - ‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * w) z :=
    (Complex.ofRealCLM.differentiableAt.comp z hs_diff).fun_mul differentiableAt_id
  have h2_holo : DifferentiableAt ℂ (fun w : ℂ => (1 - w)⁻¹) z := by
    have hnz : 1 - z ≠ 0 := by
      intro h0
      have : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h0]; simp
      linarith [mem_ball_zero_iff.mp hz]
    exact ((differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_id).inv hnz
  have h2_eq : (fun w : ℂ => (1 - star w)⁻¹) = fun w => star ((1 - w)⁻¹) := by
    funext w; simp
  have h2_diff : DifferentiableAt ℝ (fun w : ℂ => (1 - star w)⁻¹) z := by
    rw [h2_eq]
    exact Complex.conjCLE.differentiableAt.comp z (h2_holo.restrictScalars ℝ)
  have hdiv_sub := divC_sub h1_diff h2_diff
  have hdiv2 : divC (fun w : ℂ => (1 - star w)⁻¹) z = 0 := by
    rw [h2_eq]; exact divC_anti_holo h2_holo
  have hdiv1 : divC (fun w : ℂ => (((1 - ‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * w) z = 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
    have hid_diff : DifferentiableAt ℝ (fun w : ℂ => w) z := differentiableAt_id
    rw [divC_real_mul hs_diff hid_diff]
    have hdiv_id : divC (fun w : ℂ => w) z = 2 := by
      have : fderiv ℝ (fun w : ℂ => w) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
      simp [divC, this]; norm_num
    have hgrad_s : gradC (fun w : ℂ => (1 - ‖w‖ ^ 2)⁻¹) z =
        ((2 / (1 - ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) * z := by
      have hd_inv : HasDerivAt (fun t : ℝ => t⁻¹) (-((1 - ‖z‖ ^ 2) ^ 2)⁻¹) (1 - ‖z‖ ^ 2) :=
        hasDerivAt_inv hpos.ne'
      have hnorm2 : DifferentiableAt ℝ (fun w : ℂ => ‖w‖ ^ 2) z := by
        have : (fun w : ℂ => ‖w‖ ^ 2) = fun w => w.re ^ 2 + w.im ^ 2 := by
          funext w; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
        rw [this]
        exact (Complex.reCLM.differentiableAt.pow 2).fun_add (Complex.imCLM.differentiableAt.pow 2)
      have hsub : DifferentiableAt ℝ (fun w : ℂ => 1 - ‖w‖ ^ 2) z :=
        (differentiableAt_const (1 : ℝ)).fun_sub hnorm2
      have hcomp : HasFDerivAt ((fun t : ℝ => t⁻¹) ∘ fun w : ℂ => 1 - ‖w‖ ^ 2)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-((1 - ‖z‖ ^ 2) ^ 2)⁻¹)).comp
            (fderiv ℝ (fun w : ℂ => 1 - ‖w‖ ^ 2) z)) z :=
        hd_inv.hasFDerivAt.comp z hsub.hasFDerivAt
      have hgsub := gradC_const_sub (1 : ℝ) hnorm2
      rw [gradC_norm_sq] at hgsub
      set c : ℝ := 2 / (1 - ‖z‖ ^ 2) ^ 2
      change gradC ((fun t : ℝ => t⁻¹) ∘ fun w : ℂ => 1 - ‖w‖ ^ 2) z = (c : ℂ) * z
      apply Complex.ext
      · have hr := congrArg Complex.re hgsub
        simp at hr
        rw [gradC_re, hcomp.fderiv]
        simp [hr]; dsimp only [c]; ring
      · have hi := congrArg Complex.im hgsub
        simp at hi
        rw [gradC_im, hcomp.fderiv]
        simp [hi]; dsimp only [c]; ring
    rw [hdiv_id, hgrad_s]
    simp only [dotC, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    have hzsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hden : 1 - ‖z‖ ^ 2 ≠ 0 := hpos.ne'
    calc (1 - ‖z‖ ^ 2)⁻¹ * 2 + (2 / (1 - ‖z‖ ^ 2) ^ 2 * z.re * z.re +
            2 / (1 - ‖z‖ ^ 2) ^ 2 * z.im * z.im)
        = (1 - ‖z‖ ^ 2)⁻¹ * 2 + 2 / (1 - ‖z‖ ^ 2) ^ 2 * (z.re * z.re + z.im * z.im) := by ring
      _ = (1 - ‖z‖ ^ 2)⁻¹ * 2 + 2 / (1 - ‖z‖ ^ 2) ^ 2 * ‖z‖ ^ 2 := by rw [hzsq]
      _ = 2 / (1 - ‖z‖ ^ 2) ^ 2 := by field_simp [hden]; ring
  change divC (fun w => (((1 - ‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * w - (1 - star w)⁻¹) z = _
  linarith

lemma contDiffOn_X_disk : ContDiffOn ℝ ∞ X_disk (ball 0 1) := by
  have hnorm2 : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := by
    have : (fun w : ℂ => ‖w‖ ^ 2) = fun w => w.re ^ 2 + w.im ^ 2 := by
      funext w; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [this]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have h1 : ContDiffOn ℝ ∞ (fun w : ℂ => (((1 - ‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * w) (ball 0 1) := by
    have ha : ContDiffOn ℝ ∞ (fun w : ℂ => (((1 - ‖w‖ ^ 2)⁻¹ : ℝ) : ℂ)) (ball 0 1) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiffOn_const.sub hnorm2.contDiffOn).inv fun z hz => (one_sub_norm_sq_pos hz).ne')
    exact ha.mul contDiffOn_id
  have h2 : ContDiffOn ℝ ∞ (fun w : ℂ => (1 - star w)⁻¹) (ball 0 1) :=
    (contDiffOn_const.sub Complex.conjCLE.contDiff.contDiffOn).inv fun z hz =>
      one_sub_star_ne_zero hz
  exact h1.sub h2

/-! ### Part 4: The Hyperbolic Fields `L_disk`, `gradL`, `m_disk`, `D_disk`, `W_disk`, `U_disk`, `V_disk` -/

/-- Conformal factor `L(z) = log((1 - |z|²) |Φ'(z)| / 2)` on `𝔻`. -/
noncomputable def L_disk (Φ : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log (1 - ‖z‖ ^ 2) + Real.log ‖deriv Φ z‖ - Real.log 2

/-- Closed-form Euclidean gradient of `L_disk Φ` on `𝔻`:
`gradL Φ z = (-2 / (1 - |z|²)) z + conj(Φ''(z) / Φ'(z))`. -/
noncomputable def gradL (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((-2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * z + star (iteratedDeriv 2 Φ z / deriv Φ z)

/-- Smooth rescaled gradient `qField Φ z = (1 - |z|²) gradL Φ z = -2 z + (1 - |z|²) conj(Φ''/Φ')`. -/
noncomputable def qField (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (-2 : ℂ) * z + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * star (iteratedDeriv 2 Φ z / deriv Φ z)

/-- `m(z) = |∇_hyp L(z)|² / 4 = |qField Φ z|² / 16`. -/
noncomputable def m_disk (Φ : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖qField Φ z‖ ^ 2 / 16

/-- `D(z) = 1 - m(z)`. -/
noncomputable def D_disk (Φ : ℂ → ℂ) (z : ℂ) : ℝ :=
  1 - m_disk Φ z

/-- First correction field `W = ∇D - (1/2) D ∇L` in Euclidean/1-form normalization on `𝔻`. -/
noncomputable def W_disk (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  gradC (D_disk Φ) z - ((D_disk Φ z / 2 : ℝ) : ℂ) * gradL Φ z

/-- Second correction field `U = W + 2 D X` on `𝔻`. -/
noncomputable def U_disk (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  W_disk Φ z + ((2 * D_disk Φ z : ℝ) : ℂ) * X_disk z

/-- Final hyperbolic Hardy vector field `V = X + U / 30` on `𝔻`. -/
noncomputable def V_disk (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  X_disk z + ((1 / 30 : ℝ) : ℂ) * U_disk Φ z

lemma qField_eq_mul_gradL {Φ : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    qField Φ z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * gradL Φ z := by
  have hnz : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_sub_norm_sq_pos hz).ne'
  dsimp only [qField, gradL]
  push_cast at hnz ⊢
  field_simp [hnz]

/-- `gradC (L_disk Φ) z = gradL Φ z` for any holomorphic `Φ` on `𝔻` with nonvanishing derivative. -/
theorem gradC_L_disk {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (ball 0 1))
    (hΦ' : ∀ z ∈ ball (0 : ℂ) 1, deriv Φ z ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    gradC (L_disk Φ) z = gradL Φ z := by
  have hpos := one_sub_norm_sq_pos hz
  have hnorm2 : DifferentiableAt ℝ (fun w : ℂ => ‖w‖ ^ 2) z := by
    have : (fun w : ℂ => ‖w‖ ^ 2) = fun w => w.re ^ 2 + w.im ^ 2 := by
      funext w; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [this]
    exact (Complex.reCLM.differentiableAt.pow 2).fun_add (Complex.imCLM.differentiableAt.pow 2)
  have hlog1_diff : DifferentiableAt ℝ (fun w : ℂ => Real.log (1 - ‖w‖ ^ 2)) z :=
    ((differentiableAt_const (1 : ℝ)).fun_sub hnorm2).log hpos.ne'
  have hlog1_grad : gradC (fun w : ℂ => Real.log (1 - ‖w‖ ^ 2)) z =
      ((-2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * z := by
    have hsub := (differentiableAt_const (1 : ℝ)).fun_sub hnorm2
    have hcomp : HasFDerivAt (Real.log ∘ fun w : ℂ => 1 - ‖w‖ ^ 2)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 - ‖z‖ ^ 2)⁻¹).comp
          (fderiv ℝ (fun w : ℂ => 1 - ‖w‖ ^ 2) z)) z :=
      (Real.hasDerivAt_log hpos.ne').hasFDerivAt.comp z hsub.hasFDerivAt
    have hgsub := gradC_const_sub (1 : ℝ) hnorm2
    rw [gradC_norm_sq] at hgsub
    set c : ℝ := -2 / (1 - ‖z‖ ^ 2)
    change gradC (Real.log ∘ fun w : ℂ => 1 - ‖w‖ ^ 2) z = (c : ℂ) * z
    apply Complex.ext
    · have hr := congrArg Complex.re hgsub
      simp at hr
      rw [gradC_re, hcomp.fderiv]
      simp [hr]; dsimp only [c]; ring
    · have hi := congrArg Complex.im hgsub
      simp at hi
      rw [gradC_im, hcomp.fderiv]
      simp [hi]; dsimp only [c]; ring
  -- Near `z`, `Real.log ‖deriv Φ w‖ = (Complex.log (deriv Φ w / deriv Φ z)).re + Real.log ‖deriv Φ z‖`
  have hdΦ_diff : DifferentiableAt ℂ (deriv Φ) z :=
    (hΦ.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have hdz_ne : deriv Φ z ≠ 0 := hΦ' z hz
  let ψ : ℂ → ℂ := fun w => Complex.log (deriv Φ w / deriv Φ z)
  have hratio_diff : DifferentiableAt ℂ (fun w => deriv Φ w / deriv Φ z) z :=
    hdΦ_diff.div_const (deriv Φ z)
  have hratio_z : deriv Φ z / deriv Φ z = 1 := div_self hdz_ne
  have hψ_diff : DifferentiableAt ℂ ψ z := by
    have hlog_at : DifferentiableAt ℂ Complex.log (deriv Φ z / deriv Φ z) := by
      rw [hratio_z]
      exact Complex.differentiableAt_log (Or.inl zero_lt_one)
    exact hlog_at.comp z hratio_diff
  have hψ_deriv : deriv ψ z = iteratedDeriv 2 Φ z / deriv Φ z := by
    have h1 : HasDerivAt (fun w => deriv Φ w / deriv Φ z) (iteratedDeriv 2 Φ z / deriv Φ z) z := by
      have hd2 : HasDerivAt (deriv Φ) (iteratedDeriv 2 Φ z) z := by
        simpa [iteratedDeriv_succ] using hdΦ_diff.hasDerivAt
      exact hd2.div_const (deriv Φ z)
    have h2 : HasDerivAt Complex.log (1 : ℂ)⁻¹ (deriv Φ z / deriv Φ z) := by
      rw [hratio_z]
      exact Complex.hasDerivAt_log (Or.inl zero_lt_one)
    have hcomp : HasDerivAt (Complex.log ∘ fun w => deriv Φ w / deriv Φ z)
        ((1 : ℂ)⁻¹ * (iteratedDeriv 2 Φ z / deriv Φ z)) z :=
      h2.comp z h1
    change deriv (Complex.log ∘ fun w => deriv Φ w / deriv Φ z) z = _
    rw [hcomp.deriv]; simp
  have hlog2_ev : (fun w => Real.log ‖deriv Φ w‖) =ᶠ[𝓝 z]
      fun w => (ψ w).re + Real.log ‖deriv Φ z‖ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hdw_ne : deriv Φ w ≠ 0 := hΦ' w hw
    have hre : (ψ w).re = Real.log ‖deriv Φ w / deriv Φ z‖ := Complex.log_re _
    rw [hre, norm_div, Real.log_div (norm_ne_zero_iff.mpr hdw_ne) (norm_ne_zero_iff.mpr hdz_ne)]
    ring
  have hψre_diff : DifferentiableAt ℝ (fun w => (ψ w).re) z :=
    Complex.reCLM.differentiableAt.comp z (hψ_diff.restrictScalars ℝ)
  have hlog2_grad : gradC (fun w => Real.log ‖deriv Φ w‖) z =
      star (iteratedDeriv 2 Φ z / deriv Φ z) := by
    rw [gradC_congr hlog2_ev, gradC_add hψre_diff (differentiableAt_const _)]
    have hconst0 : gradC (fun _ : ℂ => Real.log ‖deriv Φ z‖) z = 0 := by
      simp [gradC, fderiv_const]
    rw [hconst0, add_zero, gradC_re_holo hψ_diff, hψ_deriv]
  have hlog2_diff : DifferentiableAt ℝ (fun w => Real.log ‖deriv Φ w‖) z :=
    (hψre_diff.fun_add (differentiableAt_const _)).congr_of_eventuallyEq hlog2_ev
  have hL : gradC (L_disk Φ) z =
      gradC (fun w => Real.log (1 - ‖w‖ ^ 2)) z + gradC (fun w => Real.log ‖deriv Φ w‖) z := by
    change gradC (fun w => (Real.log (1 - ‖w‖ ^ 2) + Real.log ‖deriv Φ w‖) - Real.log 2) z = _
    rw [gradC_sub (hlog1_diff.fun_add hlog2_diff) (differentiableAt_const _),
      gradC_add hlog1_diff hlog2_diff]
    have hconst0 : gradC (fun _ : ℂ => Real.log 2) z = 0 := by simp [gradC, fderiv_const]
    rw [hconst0, sub_zero]
  rw [hL, hlog1_grad, hlog2_grad, gradL]

/-- Smoothness (`C^∞` on `𝔻`) of `gradL`, `qField`, `m_disk`, `D_disk`, `W_disk`, `U_disk`, `V_disk`. -/
theorem contDiffOn_V_disk {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (ball 0 1))
    (hΦ' : ∀ z ∈ ball (0 : ℂ) 1, deriv Φ z ≠ 0) :
    ContDiffOn ℝ ∞ (V_disk Φ) (ball 0 1) ∧
    ContDiffOn ℝ ∞ (W_disk Φ) (ball 0 1) ∧
    ContDiffOn ℝ ∞ (D_disk Φ) (ball 0 1) ∧
    ContDiffOn ℝ ∞ (gradL Φ) (ball 0 1) := by
  have hΦ_an : AnalyticOnNhd ℂ Φ (ball 0 1) := hΦ.analyticOnNhd isOpen_ball
  have hd1_an : AnalyticOnNhd ℂ (deriv Φ) (ball 0 1) := hΦ_an.deriv
  have hd2_an : AnalyticOnNhd ℂ (iteratedDeriv 2 Φ) (ball 0 1) := by
    have : iteratedDeriv 2 Φ = deriv (deriv Φ) := by ext z; simp [iteratedDeriv_succ]
    rw [this]; exact hd1_an.deriv
  have hnorm2 : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := by
    have : (fun w : ℂ => ‖w‖ ^ 2) = fun w => w.re ^ 2 + w.im ^ 2 := by
      funext w; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [this]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hratio_sm : ContDiffOn ℝ ∞ (fun z => iteratedDeriv 2 Φ z / deriv Φ z) (ball 0 1) :=
    ((hd2_an.contDiffOn isOpen_ball.uniqueDiffOn).div
      (hd1_an.contDiffOn isOpen_ball.uniqueDiffOn) hΦ').restrict_scalars ℝ
  have hgradL_sm : ContDiffOn ℝ ∞ (gradL Φ) (ball 0 1) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => ((-2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * z) (ball 0 1) := by
      refine (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_).mul contDiff_id.contDiffOn
      exact contDiffOn_const.div (contDiffOn_const.sub hnorm2.contDiffOn)
        fun z hz => (one_sub_norm_sq_pos hz).ne'
    have h2 : ContDiffOn ℝ ∞ (fun z : ℂ => star (iteratedDeriv 2 Φ z / deriv Φ z)) (ball 0 1) :=
      Complex.conjCLE.contDiff.comp_contDiffOn hratio_sm
    exact h1.add h2
  have hq_sm : ContDiffOn ℝ ∞ (qField Φ) (ball 0 1) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => (-2 : ℂ) * z) (ball 0 1) :=
      contDiffOn_const.mul contDiff_id.contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun z : ℂ => ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        star (iteratedDeriv 2 Φ z / deriv Φ z)) (ball 0 1) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub hnorm2.contDiffOn)).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn hratio_sm)
    exact h1.add h2
  have hm_sm : ContDiffOn ℝ ∞ (m_disk Φ) (ball 0 1) := by
    have hnsq : ContDiffOn ℝ ∞ (fun z => ‖qField Φ z‖ ^ 2) (ball 0 1) := by
      have : (fun z => ‖qField Φ z‖ ^ 2) = fun z => (qField Φ z).re ^ 2 + (qField Φ z).im ^ 2 := by
        funext z; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [this]
      exact ((Complex.reCLM.contDiff.comp_contDiffOn hq_sm).pow 2).add
        ((Complex.imCLM.contDiff.comp_contDiffOn hq_sm).pow 2)
    exact hnsq.div_const 16
  have hD_sm : ContDiffOn ℝ ∞ (D_disk Φ) (ball 0 1) := contDiffOn_const.sub hm_sm
  have hgradD_sm : ContDiffOn ℝ ∞ (gradC (D_disk Φ)) (ball 0 1) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (D_disk Φ)) (ball 0 1) :=
      hD_sm.fderiv_of_isOpen isOpen_ball (by simp)
    have h1 : ContDiffOn ℝ ∞ (fun z => ((fderiv ℝ (D_disk Φ) z 1 : ℝ) : ℂ)) (ball 0 1) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd)
    have h2 : ContDiffOn ℝ ∞ (fun z => ((fderiv ℝ (D_disk Φ) z Complex.I : ℝ) : ℂ) * Complex.I) (ball 0 1) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd)).mul contDiffOn_const
    exact h1.add h2
  have hW_sm : ContDiffOn ℝ ∞ (W_disk Φ) (ball 0 1) :=
    hgradD_sm.sub ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hD_sm.div_const 2)).mul hgradL_sm)
  have hU_sm : ContDiffOn ℝ ∞ (U_disk Φ) (ball 0 1) :=
    hW_sm.add ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hD_sm)).mul contDiffOn_X_disk)
  have hV_sm : ContDiffOn ℝ ∞ (V_disk Φ) (ball 0 1) :=
    contDiffOn_X_disk.add (contDiffOn_const.mul hU_sm)
  exact ⟨hV_sm, hW_sm, hD_sm, hgradL_sm⟩

/-! ### Part 5: Disk Automorphisms and Hyperbolic Invariance -/

/-- Disk automorphism `M(w) = (u w + z₀) / (1 + conj z₀ * u * w)` sending `0 ↦ z₀`
with rotation factor `u` (`‖u‖ = 1`). -/
noncomputable def diskAut (u z₀ w : ℂ) : ℂ :=
  (u * w + z₀) / (1 + star z₀ * u * w)

lemma diskAut_denom_ne_zero {u z₀ w : ℂ} (hu : ‖u‖ = 1) (hz₀ : ‖z₀‖ < 1) (hw : ‖w‖ < 1) :
    1 + star z₀ * u * w ≠ 0 := by
  intro h0
  have h1 : ‖star z₀ * u * w‖ = 1 := by
    have : star z₀ * u * w = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one]
  rw [norm_mul, norm_mul, norm_star, hu, mul_one] at h1
  nlinarith [norm_nonneg z₀, norm_nonneg w]

lemma diskAut_mapsTo {u z₀ w : ℂ} (hu : ‖u‖ = 1) (hz₀ : ‖z₀‖ < 1) (hw : ‖w‖ < 1) :
    diskAut u z₀ w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, diskAut, norm_div, div_lt_one (norm_pos_iff.mpr (diskAut_denom_ne_zero hu hz₀ hw))]
  have hdiff : ‖1 + star z₀ * u * w‖ ^ 2 - ‖u * w + z₀‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hu
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith [hu_sq]
  have hpos : 0 < (1 - ‖z₀‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    have h1 : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
    have h2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    positivity
  nlinarith [norm_nonneg (u * w + z₀), norm_nonneg (1 + star z₀ * u * w)]

lemma diskAut_zero (u z₀ : ℂ) : diskAut u z₀ 0 = z₀ := by simp [diskAut]

lemma hasDerivAt_diskAut {u z₀ w : ℂ} (hu : ‖u‖ = 1) (hz₀ : ‖z₀‖ < 1) (hw : ‖w‖ < 1) :
    HasDerivAt (diskAut u z₀) (u * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / (1 + star z₀ * u * w) ^ 2) w := by
  have hden := diskAut_denom_ne_zero hu hz₀ hw
  have hnum : HasDerivAt (fun ζ => u * ζ + z₀) u w := by
    simpa using ((hasDerivAt_id w).const_mul u).add_const z₀
  have hden_d : HasDerivAt (fun ζ => 1 + star z₀ * u * ζ) (star z₀ * u) w := by
    simpa using (hasDerivAt_const w (1 : ℂ)).fun_add ((hasDerivAt_id w).const_mul (star z₀ * u))
  have hq : HasDerivAt (diskAut u z₀)
      ((u * (1 + star z₀ * u * w) - (u * w + z₀) * (star z₀ * u)) / (1 + star z₀ * u * w) ^ 2) w :=
    hnum.fun_div hden_d hden
  convert hq using 1
  have hzz : z₀ * star z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have : u * (1 + star z₀ * u * w) - (u * w + z₀) * (star z₀ * u) = u * (1 - z₀ * star z₀) := by ring
  rw [this, hzz]
  push_cast
  ring

lemma diskAut_differentiableOn {u z₀ : ℂ} (hu : ‖u‖ = 1) (hz₀ : ‖z₀‖ < 1) :
    DifferentiableOn ℂ (diskAut u z₀) (ball 0 1) :=
  fun w hw => (hasDerivAt_diskAut hu hz₀ (mem_ball_zero_iff.mp hw)).differentiableAt.differentiableWithinAt

lemma diskAut_injOn {u z₀ : ℂ} (hu : ‖u‖ = 1) (hz₀ : ‖z₀‖ < 1) :
    InjOn (diskAut u z₀) (ball 0 1) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hd1 := diskAut_denom_ne_zero hu hz₀ (mem_ball_zero_iff.mp hw₁)
  have hd2 := diskAut_denom_ne_zero hu hz₀ (mem_ball_zero_iff.mp hw₂)
  dsimp only [diskAut] at heq
  have hmul := (div_eq_div_iff hd1 hd2).mp heq
  have hzz : z₀ * star z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hfac : u * (1 - z₀ * star z₀) * (w₁ - w₂) = 0 := by linear_combination hmul
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have h1z_ne : (1 : ℂ) - z₀ * star z₀ ≠ 0 := by
    rw [hzz]; exact_mod_cast (show (1 : ℝ) - ‖z₀‖ ^ 2 ≠ 0 by nlinarith [norm_nonneg z₀])
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact (mul_ne_zero hu_ne h1z_ne h0).elim
  · exact sub_eq_zero.mp h0

lemma diskAut_bijOn {u z₀ : ℂ} (hu : ‖u‖ = 1) (hz₀ : ‖z₀‖ < 1) :
    BijOn (diskAut u z₀) (ball 0 1) (ball 0 1) := by
  refine ⟨fun w hw => diskAut_mapsTo hu hz₀ (mem_ball_zero_iff.mp hw), diskAut_injOn hu hz₀, ?_⟩
  intro y hy
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hu_inv : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  have hnz₀ : ‖-z₀‖ < 1 := by rwa [norm_neg]
  let w : ℂ := u⁻¹ * ((y - z₀) / (1 - star z₀ * y))
  have hw_mem : w ∈ ball (0 : ℂ) 1 := by
    have hmob : (y - z₀) / (1 - star z₀ * y) ∈ ball (0 : ℂ) 1 := by
      have := diskAut_mapsTo (u := 1) (z₀ := -z₀) (w := y) norm_one hnz₀ (mem_ball_zero_iff.mp hy)
      simpa [diskAut, sub_eq_add_neg] using this
    rw [mem_ball_zero_iff, norm_mul, hu_inv, one_mul]
    exact mem_ball_zero_iff.mp hmob
  refine ⟨w, hw_mem, ?_⟩
  have hden_y : 1 - star z₀ * y ≠ 0 := by
    have := diskAut_denom_ne_zero (u := 1) (z₀ := -z₀) (w := y) norm_one hnz₀ (mem_ball_zero_iff.mp hy)
    simpa [sub_eq_add_neg] using this
  have hden_w := diskAut_denom_ne_zero hu hz₀ (mem_ball_zero_iff.mp hw_mem)
  have hzz : z₀ * star z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1z_ne : (1 : ℂ) - z₀ * star z₀ ≠ 0 := by
    rw [hzz]; exact_mod_cast (show (1 : ℝ) - ‖z₀‖ ^ 2 ≠ 0 by nlinarith [norm_nonneg z₀])
  dsimp only [diskAut, w]
  rw [mul_inv_cancel_left₀ hu_ne]
  have hden_sub : 1 + star z₀ * ((y - z₀) / (1 - star z₀ * y)) = (1 - z₀ * star z₀) / (1 - star z₀ * y) := by
    field_simp [hden_y]; ring
  rw [show star z₀ * u * (u⁻¹ * ((y - z₀) / (1 - star z₀ * y))) =
      star z₀ * ((y - z₀) / (1 - star z₀ * y)) by
    rw [mul_assoc, mul_inv_cancel_left₀ hu_ne]]
  rw [hden_sub]
  have hnum_sub : (y - z₀) / (1 - star z₀ * y) + z₀ = (1 - z₀ * star z₀) * y / (1 - star z₀ * y) := by
    rw [div_add' _ _ _ hden_y]
    congr 1; ring
  rw [hnum_sub]
  field_simp [hden_y, h1z_ne]

lemma diskAut_hyperbolic_invariance {u z₀ w : ℂ} (hu : ‖u‖ = 1) (hz₀ : ‖z₀‖ < 1) (hw : ‖w‖ < 1) :
    (1 - ‖w‖ ^ 2) * ‖deriv (diskAut u z₀) w‖ = 1 - ‖diskAut u z₀ w‖ ^ 2 := by
  have hd := (hasDerivAt_diskAut hu hz₀ hw).deriv
  have hden := diskAut_denom_ne_zero hu hz₀ hw
  have hden_pos : 0 < ‖1 + star z₀ * u * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have h1z_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have hdiff : ‖1 + star z₀ * u * w‖ ^ 2 - ‖u * w + z₀‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hu
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith [hu_sq]
  rw [hd, diskAut, norm_div, norm_div, norm_mul, hu, one_mul, Complex.norm_real,
    Real.norm_of_nonneg h1z_pos.le, norm_pow, div_pow]
  field_simp [hden_pos.ne']
  linarith

/-! ### Part 6: Local Jet Formulas (2.2) at `w = 0` -/

/-- For a holomorphic `G` on the disk with nonvanishing derivative, suppose
`iteratedDeriv 2 G 0 / (4 * deriv G 0)` is real with value `x`. The formulas at zero
give the gradient and Laplacian of `L`, the values of `m` and `D`, the gradient of `D`,
and the norm and divergence of `W`. The norm formula uses `|x|`.
The application chooses a rotation with `x ≥ 0`. -/
theorem local_jets_at_zero {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hG' : ∀ w ∈ ball (0 : ℂ) 1, deriv G w ≠ 0)
    {x : ℝ} (hx_eq : iteratedDeriv 2 G 0 / (4 * deriv G 0) = (x : ℂ)) :
    let g : ℂ → ℂ := fun w => (G w - G 0) / deriv G 0
    let b : ℂ := iteratedDeriv 3 g 0 / 6
    let B : ℂ := 3 * b - 8 * (x : ℂ) ^ 2
    let Z : ℂ := B - (x : ℂ) ^ 2
    let m : ℝ := x ^ 2
    let D : ℝ := 1 - m
    gradL G 0 = 4 * (x : ℂ) ∧
    divC (gradL G) 0 = -4 ∧
    m_disk G 0 = m ∧
    D_disk G 0 = D ∧
    gradC (D_disk G) 0 = -(x : ℂ) * (star B - 1) ∧
    ‖W_disk G 0‖ = |x| * ‖Z + (D : ℂ)‖ ∧
    divC (W_disk G) 0 = 6 * m + (D ^ 2 - ‖Z‖ ^ 2) := by
  intro g b B Z m D
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have hG0' : deriv G 0 ≠ 0 := hG' 0 (mem_ball_self zero_lt_one)
  have hG_an : AnalyticOnNhd ℂ G (ball 0 1) := hG.analyticOnNhd isOpen_ball
  have hG1_an : AnalyticOnNhd ℂ (deriv G) (ball 0 1) := hG_an.deriv
  have hG2_an : AnalyticOnNhd ℂ (iteratedDeriv 2 G) (ball 0 1) := by
    have : iteratedDeriv 2 G = deriv (deriv G) := by ext w; simp [iteratedDeriv_succ]
    rw [this]; exact hG1_an.deriv
  -- Holomorphic ratio `ψ w = G'' w / G' w` on `ball 0 1`
  let ψ : ℂ → ℂ := fun w => iteratedDeriv 2 G w / deriv G w
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    hG2_an.differentiableOn.div hG1_an.differentiableOn hG'
  have hψ_an : AnalyticOnNhd ℂ ψ (ball 0 1) := hψ_diff.analyticOnNhd isOpen_ball
  have hψ0 : ψ 0 = 4 * (x : ℂ) := by
    dsimp only [ψ]
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have h1 : iteratedDeriv 2 G 0 = (x : ℂ) * (4 * deriv G 0) :=
      (div_eq_iff (mul_ne_zero h4 hG0')).mp hx_eq
    rw [h1]; field_simp [hG0']
  -- Relate `iteratedDeriv 3 g 0` to `iteratedDeriv 3 G 0 / deriv G 0`
  have hg_d1 : ∀ w ∈ ball (0 : ℂ) 1, deriv g w = deriv G w / deriv G 0 := by
    intro w hw
    have hd := (hG.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    exact ((hd.sub_const (G 0)).div_const (deriv G 0)).deriv
  have hg_d2 : ∀ w ∈ ball (0 : ℂ) 1, iteratedDeriv 2 g w = iteratedDeriv 2 G w / deriv G 0 := by
    intro w hw
    have hev : deriv g =ᶠ[𝓝 w] fun ζ => deriv G ζ / deriv G 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hg_d1
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hd := (hG1_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    simpa [iteratedDeriv_succ] using (hd.div_const (deriv G 0)).deriv
  have hg_d3 : iteratedDeriv 3 g 0 = iteratedDeriv 3 G 0 / deriv G 0 := by
    have hev : iteratedDeriv 2 g =ᶠ[𝓝 (0 : ℂ)] fun ζ => iteratedDeriv 2 G ζ / deriv G 0 :=
      Filter.eventually_of_mem hmem hg_d2
    rw [iteratedDeriv_succ (n := 2), hev.deriv_eq]
    have hd := (hG2_an.differentiableOn.differentiableAt hmem).hasDerivAt
    simpa [iteratedDeriv_succ] using (hd.div_const (deriv G 0)).deriv
  have hdψ0 : deriv ψ 0 = 2 * B := by
    have h1 : HasDerivAt (iteratedDeriv 2 G) (iteratedDeriv 3 G 0) 0 := by
      simpa [iteratedDeriv_succ] using (hG2_an.differentiableOn.differentiableAt hmem).hasDerivAt
    have h2 : HasDerivAt (deriv G) (iteratedDeriv 2 G 0) 0 := by
      simpa [iteratedDeriv_succ] using (hG1_an.differentiableOn.differentiableAt hmem).hasDerivAt
    have hq := (h1.fun_div h2 hG0').deriv
    have hG2_eq : iteratedDeriv 2 G 0 = 4 * (x : ℂ) * deriv G 0 := by
      have h4 : (4 : ℂ) ≠ 0 := by norm_num
      have := (div_eq_iff (mul_ne_zero h4 hG0')).mp hx_eq
      linear_combination this
    have hG3_eq : iteratedDeriv 3 G 0 = 6 * b * deriv G 0 := by
      dsimp only [b]; rw [hg_d3]; field_simp [hG0']
    dsimp only [ψ, B]
    rw [hq, hG2_eq, hG3_eq]
    field_simp [hG0']
    ring
  -- 1. `gradL G 0 = 4 x`
  have hgradL0 : gradL G 0 = 4 * (x : ℂ) := by
    simp [gradL, show iteratedDeriv 2 G 0 / deriv G 0 = ψ 0 from rfl, hψ0]
  -- 2. `divC (gradL G) 0 = -4`
  have hdivL0 : divC (gradL G) 0 = -4 := by
    have h1 : DifferentiableAt ℝ (fun w : ℂ => ((-2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ) * w) 0 := by
      have hnorm2 : DifferentiableAt ℝ (fun w : ℂ => ‖w‖ ^ 2) (0 : ℂ) := by
        have : (fun w : ℂ => ‖w‖ ^ 2) = fun w => w.re ^ 2 + w.im ^ 2 := by
          funext w; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
        rw [this]
        exact (Complex.reCLM.differentiableAt.pow 2).fun_add (Complex.imCLM.differentiableAt.pow 2)
      have hc1 : DifferentiableAt ℝ (fun _ : ℂ => (-2 : ℝ)) (0 : ℂ) := differentiableAt_const _
      have hc2 : DifferentiableAt ℝ (fun _ : ℂ => (1 : ℝ)) (0 : ℂ) := differentiableAt_const _
      have hs : DifferentiableAt ℝ (fun w : ℂ => (-2 : ℝ) / (1 - ‖w‖ ^ 2)) (0 : ℂ) := by
        have hden : DifferentiableAt ℝ (fun w : ℂ => (1 : ℝ) - ‖w‖ ^ 2) (0 : ℂ) := hc2.fun_sub hnorm2
        have h1 : DifferentiableAt ℝ (fun w : ℂ => (-2 : ℝ) * (1 - ‖w‖ ^ 2)⁻¹) (0 : ℂ) :=
          hc1.fun_mul (hden.inv (by simp))
        simpa [div_eq_mul_inv] using h1
      exact (Complex.ofRealCLM.differentiableAt.comp (0 : ℂ) hs).fun_mul differentiableAt_id
    have h2 : DifferentiableAt ℝ (fun w => star (ψ w)) (0 : ℂ) :=
      Complex.conjCLE.differentiableAt.comp (0 : ℂ) ((hψ_diff.differentiableAt hmem).restrictScalars ℝ)
    have hdiv2 : divC (fun w => star (ψ w)) 0 = 0 :=
      divC_anti_holo (hψ_diff.differentiableAt hmem)
    have hdiv1 : divC (fun w : ℂ => ((-2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ) * w) 0 = -4 := by
      have hnorm2 : DifferentiableAt ℝ (fun w : ℂ => ‖w‖ ^ 2) (0 : ℂ) := by
        have : (fun w : ℂ => ‖w‖ ^ 2) = fun w => w.re ^ 2 + w.im ^ 2 := by
          funext w; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
        rw [this]
        exact (Complex.reCLM.differentiableAt.pow 2).fun_add (Complex.imCLM.differentiableAt.pow 2)
      have hc1 : DifferentiableAt ℝ (fun _ : ℂ => (-2 : ℝ)) (0 : ℂ) := differentiableAt_const _
      have hc2 : DifferentiableAt ℝ (fun _ : ℂ => (1 : ℝ)) (0 : ℂ) := differentiableAt_const _
      have hs : DifferentiableAt ℝ (fun w : ℂ => (-2 : ℝ) / (1 - ‖w‖ ^ 2)) (0 : ℂ) := by
        have hden : DifferentiableAt ℝ (fun w : ℂ => (1 : ℝ) - ‖w‖ ^ 2) (0 : ℂ) := hc2.fun_sub hnorm2
        have h1 : DifferentiableAt ℝ (fun w : ℂ => (-2 : ℝ) * (1 - ‖w‖ ^ 2)⁻¹) (0 : ℂ) :=
          hc1.fun_mul (hden.inv (by simp))
        simpa [div_eq_mul_inv] using h1
      have hid_diff : DifferentiableAt ℝ (fun w : ℂ => w) (0 : ℂ) := differentiableAt_id
      rw [divC_real_mul hs hid_diff]
      have hdiv_id : divC (fun w : ℂ => w) 0 = 2 := by
        have : fderiv ℝ (fun w : ℂ => w) 0 = ContinuousLinearMap.id ℝ ℂ := fderiv_id
        simp [divC, this]; norm_num
      simp [hdiv_id, dotC]
      norm_num
    change divC (fun w => ((-2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ) * w + star (ψ w)) 0 = -4
    rw [divC_add h1 h2, hdiv1, hdiv2, add_zero]
  -- 3. `m_disk G 0 = x^2` and `D_disk G 0 = 1 - x^2`
  have hq0 : qField G 0 = 4 * (x : ℂ) := by
    simp [qField, show iteratedDeriv 2 G 0 / deriv G 0 = ψ 0 from rfl, hψ0]
  have hm0 : m_disk G 0 = m := by
    rw [m_disk, hq0, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    dsimp only [m]; ring
  have hD0 : D_disk G 0 = D := by rw [D_disk, hm0]
  -- 4. Compute derivatives of `qField G` at `w = 0` (and near `0`)!
  -- `qField G w = -2 w + (1 - ‖w‖²) * star (ψ w)`
  have hq_fderiv : ∀ w ∈ ball (0 : ℂ) 1,
      fderiv ℝ (qField G) w 1 =
        (-2 : ℂ) + (((-2 * w.re : ℝ) : ℂ) * star (ψ w)) +
          ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * star (deriv ψ w) ∧
      fderiv ℝ (qField G) w Complex.I =
        (-2 : ℂ) * Complex.I + (((-2 * w.im : ℝ) : ℂ) * star (ψ w)) +
          ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (-Complex.I * star (deriv ψ w)) := by
    intro w hw
    have hψw : DifferentiableAt ℂ ψ w := hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw)
    have h1 : HasFDerivAt (fun ζ : ℂ => (-2 : ℂ) * ζ) ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) w := by
      have h1' : HasFDerivAt (fun ζ : ℂ => (-2 : ℝ) • ζ) ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_id w).const_smul (-2 : ℝ)
      simpa [Complex.real_smul] using h1'
    have hs_deriv : HasFDerivAt (fun ζ : ℂ => (1 : ℝ) - ‖ζ‖ ^ 2)
        ((-2 * w.re) • Complex.reCLM + (-2 * w.im) • Complex.imCLM) w := by
      have : (fun ζ : ℂ => (1 : ℝ) - ‖ζ‖ ^ 2) = fun ζ => 1 - (ζ.re * ζ.re + ζ.im * ζ.im) := by
        funext ζ; rw [Complex.sq_norm, Complex.normSq_apply]
      rw [this]
      have ha : HasFDerivAt (fun ζ : ℂ => ζ.re * ζ.re) (w.re • Complex.reCLM + w.re • Complex.reCLM) w :=
        Complex.reCLM.hasFDerivAt.fun_mul Complex.reCLM.hasFDerivAt
      have hb : HasFDerivAt (fun ζ : ℂ => ζ.im * ζ.im) (w.im • Complex.imCLM + w.im • Complex.imCLM) w :=
        Complex.imCLM.hasFDerivAt.fun_mul Complex.imCLM.hasFDerivAt
      refine ((hasFDerivAt_const (1 : ℝ) w).fun_sub (ha.fun_add hb)).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    have hstarψ : HasFDerivAt (fun ζ => star (ψ ζ))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ ψ w)) w :=
      Complex.conjCLE.hasFDerivAt.comp w (hψw.restrictScalars ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun ζ => ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) * star (ψ ζ))
        ((1 - ‖w‖ ^ 2) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ ψ w)) +
          ((-2 * w.re) • Complex.reCLM + (-2 * w.im) • Complex.imCLM).smulRight (star (ψ w))) w := by
      have hsm : HasFDerivAt (fun ζ => (1 - ‖ζ‖ ^ 2) • star (ψ ζ))
          ((1 - ‖w‖ ^ 2) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ ψ w)) +
            ((-2 * w.re) • Complex.reCLM + (-2 * w.im) • Complex.imCLM).smulRight (star (ψ w))) w :=
        hs_deriv.smul hstarψ
      simpa [Complex.real_smul] using hsm
    have htot := h1.fun_add h2
    have ⟨hψ1, hψI⟩ := fderiv_real_of_holo hψw
    have hq_eq : qField G = fun ζ => (-2 : ℂ) * ζ + ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) * star (ψ ζ) := rfl
    rw [hq_eq, htot.fderiv]
    constructor
    · simp [hψ1, Complex.real_smul]; ring
    · simp [hψI, Complex.real_smul]; ring
  -- Explicit formula for `gradC (D_disk G) w` for all `w ∈ ball 0 1`!
  -- `D_disk G w = 1 - ‖qField G w‖² / 16`, so:
  -- `fderiv ℝ (D_disk G) w v = -(1 / 8) * dotC (qField G w) (fderiv ℝ (qField G) w v)`!
  have hD_fderiv : ∀ w ∈ ball (0 : ℂ) 1,
      fderiv ℝ (D_disk G) w 1 = -(1 / 8 : ℝ) * dotC (qField G w) (fderiv ℝ (qField G) w 1) ∧
      fderiv ℝ (D_disk G) w Complex.I =
        -(1 / 8 : ℝ) * dotC (qField G w) (fderiv ℝ (qField G) w Complex.I) := by
    intro w hw
    have hq_sm := (contDiffOn_V_disk hG hG')
    have hq_diff : DifferentiableAt ℝ (qField G) w := by
      -- Build directly from `hψ_diff`
      have hψw : DifferentiableAt ℂ ψ w := hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw)
      have hnorm2 : DifferentiableAt ℝ (fun ζ : ℂ => ‖ζ‖ ^ 2) w := by
        have : (fun ζ : ℂ => ‖ζ‖ ^ 2) = fun ζ => ζ.re ^ 2 + ζ.im ^ 2 := by
          funext ζ; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
        rw [this]
        exact (Complex.reCLM.differentiableAt.pow 2).fun_add (Complex.imCLM.differentiableAt.pow 2)
      exact ((differentiableAt_const (-2 : ℂ)).fun_mul differentiableAt_id).fun_add
        ((Complex.ofRealCLM.differentiableAt.comp w ((differentiableAt_const (1 : ℝ)).fun_sub hnorm2)).fun_mul
          (Complex.conjCLE.differentiableAt.comp w (hψw.restrictScalars ℝ)))
    have hre_d : HasFDerivAt (fun ζ => (qField G ζ).re) (Complex.reCLM.comp (fderiv ℝ (qField G) w)) w :=
      Complex.reCLM.hasFDerivAt.comp w hq_diff.hasFDerivAt
    have him_d : HasFDerivAt (fun ζ => (qField G ζ).im) (Complex.imCLM.comp (fderiv ℝ (qField G) w)) w :=
      Complex.imCLM.hasFDerivAt.comp w hq_diff.hasFDerivAt
    have hsq_d : HasFDerivAt (fun ζ => ‖qField G ζ‖ ^ 2)
        ((2 * (qField G w).re) • (Complex.reCLM.comp (fderiv ℝ (qField G) w)) +
         (2 * (qField G w).im) • (Complex.imCLM.comp (fderiv ℝ (qField G) w))) w := by
      have : (fun ζ => ‖qField G ζ‖ ^ 2) = fun ζ => (qField G ζ).re * (qField G ζ).re + (qField G ζ).im * (qField G ζ).im := by
        funext ζ; rw [Complex.sq_norm, Complex.normSq_apply]
      rw [this]
      have ha := hre_d.fun_mul hre_d
      have hb := him_d.fun_mul him_d
      convert ha.fun_add hb using 1
      ext v; simp [smul_eq_mul]; ring
    have hD_d : HasFDerivAt (D_disk G)
        (-((1 / 16 : ℝ) • ((2 * (qField G w).re) • (Complex.reCLM.comp (fderiv ℝ (qField G) w)) +
          (2 * (qField G w).im) • (Complex.imCLM.comp (fderiv ℝ (qField G) w))))) w := by
      have : D_disk G = fun ζ => 1 - (1 / 16 : ℝ) • ‖qField G ζ‖ ^ 2 := by
        funext ζ; simp [D_disk, m_disk, smul_eq_mul]; ring
      rw [this]
      have hsub := (hasFDerivAt_const (1 : ℝ) w).fun_sub (hsq_d.const_smul (1 / 16 : ℝ))
      simpa using hsub
    rw [hD_d.fderiv]
    constructor <;> (simp [dotC]; ring)
  -- 5. Evaluate `gradC (D_disk G) 0` and `W_disk G 0`
  have ⟨hq1_0, hqI_0⟩ := hq_fderiv 0 (mem_ball_self zero_lt_one)
  simp only [Complex.zero_re, Complex.zero_im, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.ofReal_one, one_mul, hdψ0] at hq1_0 hqI_0
  have ⟨hD1_0, hDI_0⟩ := hD_fderiv 0 (mem_ball_self zero_lt_one)
  rw [hq0, hq1_0] at hD1_0
  rw [hq0, hqI_0] at hDI_0
  have hgradD0 : gradC (D_disk G) 0 = -(x : ℂ) * (star B - 1) := by
    apply Complex.ext
    · rw [gradC_re, hD1_0]
      simp [dotC]; ring
    · rw [gradC_im, hDI_0]
      simp [dotC]; ring
  have hW0 : W_disk G 0 = -(x : ℂ) * (star Z + (D : ℂ)) := by
    rw [W_disk, hgradD0, hD0, hgradL0]
    dsimp only [Z, D, m]
    push_cast
    simp only [star_sub, star_pow, Complex.star_def, Complex.conj_ofReal]
    ring
  have hnormW0 : ‖W_disk G 0‖ = |x| * ‖Z + (D : ℂ)‖ := by
    rw [hW0, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hstar : ‖star Z + (D : ℂ)‖ = ‖Z + (D : ℂ)‖ := by
      have : star Z + (D : ℂ) = star (Z + (D : ℂ)) := by simp
      rw [this, norm_star]
    rw [hstar]
  -- 6. Compute `divC (gradC (D_disk G)) 0 = 8 m - 1 - ‖B‖²`!
  -- Using `fderiv ℝ (D_disk G) w 1 = -(1/8) * dotC (q w) (q_1 w)` and
  -- `fderiv ℝ (D_disk G) w I = -(1/8) * dotC (q w) (q_I w)` on `ball 0 1`!
  have hlapD0 : divC (gradC (D_disk G)) 0 = 8 * m - 1 - ‖B‖ ^ 2 := by
    let q1 : ℂ → ℂ := fun w => (-2 : ℂ) + (((-2 * w.re : ℝ) : ℂ) * star (ψ w)) +
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * star (deriv ψ w)
    let qI : ℂ → ℂ := fun w => (-2 : ℂ) * Complex.I + (((-2 * w.im : ℝ) : ℂ) * star (ψ w)) +
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (-Complex.I * star (deriv ψ w))
    have hgradD_ev : gradC (D_disk G) =ᶠ[𝓝 (0 : ℂ)] fun w =>
        ((-(1 / 8 : ℝ) * dotC (qField G w) (q1 w) : ℝ) : ℂ) +
        ((-(1 / 8 : ℝ) * dotC (qField G w) (qI w) : ℝ) : ℂ) * Complex.I := by
      filter_upwards [hmem] with w hw
      have ⟨ha, hb⟩ := hD_fderiv w hw
      have ⟨hc, hd⟩ := hq_fderiv w hw
      rw [gradC, ha, hb, hc, hd]
    rw [divC_congr hgradD_ev]
    -- Differentiate `q1` in direction `1` and `qI` in direction `I` at `0`!
    have hψ_at0 : DifferentiableAt ℂ ψ 0 := hψ_diff.differentiableAt hmem
    have hdψ_at0 : DifferentiableAt ℂ (deriv ψ) 0 :=
      hψ_an.deriv.differentiableOn.differentiableAt hmem
    have hnorm2_d0 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
      have : (fun w : ℂ => ‖w‖ ^ 2) = fun w => w.re * w.re + w.im * w.im := by
        funext w; rw [Complex.sq_norm, Complex.normSq_apply]
      rw [this]
      have ha : HasFDerivAt (fun w : ℂ => w.re * w.re)
          ((0 : ℂ).re • Complex.reCLM + (0 : ℂ).re • Complex.reCLM) (0 : ℂ) :=
        (Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).fun_mul (Complex.reCLM.hasFDerivAt (x := (0 : ℂ)))
      have hb : HasFDerivAt (fun w : ℂ => w.im * w.im)
          ((0 : ℂ).im • Complex.imCLM + (0 : ℂ).im • Complex.imCLM) (0 : ℂ) :=
        (Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).fun_mul (Complex.imCLM.hasFDerivAt (x := (0 : ℂ)))
      refine (ha.fun_add hb).congr_fderiv ?_
      ext v; simp
    have hq_at0 : DifferentiableAt ℝ (qField G) 0 := by
      have h1 : DifferentiableAt ℝ (fun w : ℂ => (-2 : ℂ) * w) 0 :=
        (differentiableAt_const (-2 : ℂ)).fun_mul differentiableAt_id
      have h2 : DifferentiableAt ℝ (fun w : ℂ => ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * star (ψ w)) 0 :=
        (Complex.ofRealCLM.differentiableAt.comp 0
          ((differentiableAt_const (1 : ℝ)).fun_sub hnorm2_d0.differentiableAt)).fun_mul
          (Complex.conjCLE.differentiableAt.comp 0 (hψ_at0.restrictScalars ℝ))
      exact h1.fun_add h2
    have hq1_at0 : DifferentiableAt ℝ q1 0 := by
      have ha : DifferentiableAt ℝ (fun w : ℂ => ((-2 * w.re : ℝ) : ℂ) * star (ψ w)) 0 :=
        (Complex.ofRealCLM.differentiableAt.comp 0
          ((differentiableAt_const (-2 : ℝ)).fun_mul Complex.reCLM.differentiableAt)).fun_mul
          (Complex.conjCLE.differentiableAt.comp 0 (hψ_at0.restrictScalars ℝ))
      have hb : DifferentiableAt ℝ (fun w : ℂ => ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * star (deriv ψ w)) 0 :=
        (Complex.ofRealCLM.differentiableAt.comp 0
          ((differentiableAt_const (1 : ℝ)).fun_sub hnorm2_d0.differentiableAt)).fun_mul
          (Complex.conjCLE.differentiableAt.comp 0 (hdψ_at0.restrictScalars ℝ))
      exact ((differentiableAt_const (-2 : ℂ)).fun_add ha).fun_add hb
    have hqI_at0 : DifferentiableAt ℝ qI 0 := by
      have ha : DifferentiableAt ℝ (fun w : ℂ => ((-2 * w.im : ℝ) : ℂ) * star (ψ w)) 0 :=
        (Complex.ofRealCLM.differentiableAt.comp 0
          ((differentiableAt_const (-2 : ℝ)).fun_mul Complex.imCLM.differentiableAt)).fun_mul
          (Complex.conjCLE.differentiableAt.comp 0 (hψ_at0.restrictScalars ℝ))
      have hb : DifferentiableAt ℝ (fun w : ℂ => ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (-Complex.I * star (deriv ψ w))) 0 :=
        (Complex.ofRealCLM.differentiableAt.comp 0
          ((differentiableAt_const (1 : ℝ)).fun_sub hnorm2_d0.differentiableAt)).fun_mul
          ((differentiableAt_const (-Complex.I)).fun_mul
            (Complex.conjCLE.differentiableAt.comp 0 (hdψ_at0.restrictScalars ℝ)))
      exact ((differentiableAt_const ((-2 : ℂ) * Complex.I)).fun_add ha).fun_add hb
    -- Evaluate `fderiv ℝ q1 0 1` and `fderiv ℝ qI 0 I`:
    have hq1_d1 : fderiv ℝ q1 0 1 = -2 * star (ψ 0) + star (deriv (deriv ψ) 0) := by
      have hs1 : HasFDerivAt (fun w : ℂ => ((-2 * w.re : ℝ) : ℂ) * star (ψ w))
          ((-2 * (0 : ℂ).re) • fderiv ℝ (fun w => star (ψ w)) 0 +
            ((-2 : ℝ) • Complex.reCLM).smulRight (star (ψ 0))) 0 := by
        have hre : HasFDerivAt (fun w : ℂ => -2 * w.re) ((-2 : ℝ) • Complex.reCLM) 0 := by
          have h1' : HasFDerivAt (fun w : ℂ => (-2 : ℝ) • w.re) ((-2 : ℝ) • Complex.reCLM) 0 :=
            Complex.reCLM.hasFDerivAt.const_smul (-2 : ℝ)
          simpa [smul_eq_mul] using h1'
        have hstar : HasFDerivAt (fun w => star (ψ w)) (fderiv ℝ (fun w => star (ψ w)) 0) 0 :=
          (Complex.conjCLE.differentiableAt.comp 0 (hψ_at0.restrictScalars ℝ)).hasFDerivAt
        have hsm : HasFDerivAt (fun w : ℂ => (-2 * w.re) • star (ψ w))
            ((-2 * (0 : ℂ).re) • fderiv ℝ (fun w => star (ψ w)) 0 +
              ((-2 : ℝ) • Complex.reCLM).smulRight (star (ψ 0))) 0 :=
          hre.smul hstar
        simpa [Complex.real_smul] using hsm
      have hs2 : HasFDerivAt (fun w : ℂ => ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * star (deriv ψ w))
          ((1 - ‖(0 : ℂ)‖ ^ 2) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (deriv ψ) 0)) +
            (0 : ℂ →L[ℝ] ℝ).smulRight (star (deriv ψ 0))) 0 := by
        have h1m : HasFDerivAt (fun w : ℂ => (1 : ℝ) - ‖w‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
          simpa using (hasFDerivAt_const (1 : ℝ) (0 : ℂ)).fun_sub hnorm2_d0
        have hsd : HasFDerivAt (fun w => star (deriv ψ w))
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (deriv ψ) 0)) 0 :=
          Complex.conjCLE.hasFDerivAt.comp 0 (hdψ_at0.restrictScalars ℝ).hasFDerivAt
        have hsm : HasFDerivAt (fun w : ℂ => (1 - ‖w‖ ^ 2) • star (deriv ψ w))
            ((1 - ‖(0 : ℂ)‖ ^ 2) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (deriv ψ) 0)) +
              (0 : ℂ →L[ℝ] ℝ).smulRight (star (deriv ψ 0))) 0 :=
          h1m.smul hsd
        simpa [Complex.real_smul] using hsm
      have htot := ((hasFDerivAt_const (-2 : ℂ) (0 : ℂ)).fun_add hs1).fun_add hs2
      have ⟨hd1, _⟩ := fderiv_real_of_holo hdψ_at0
      change fderiv ℝ (fun w => (-2 : ℂ) + (((-2 * w.re : ℝ) : ℂ) * star (ψ w)) +
          ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * star (deriv ψ w)) 0 1 = _
      rw [htot.fderiv]
      simp [hd1, Complex.real_smul]
    have hqI_dI : fderiv ℝ qI 0 Complex.I = -2 * star (ψ 0) - star (deriv (deriv ψ) 0) := by
      have hs1 : HasFDerivAt (fun w : ℂ => ((-2 * w.im : ℝ) : ℂ) * star (ψ w))
          ((-2 * (0 : ℂ).im) • fderiv ℝ (fun w => star (ψ w)) 0 +
            ((-2 : ℝ) • Complex.imCLM).smulRight (star (ψ 0))) 0 := by
        have him : HasFDerivAt (fun w : ℂ => -2 * w.im) ((-2 : ℝ) • Complex.imCLM) 0 := by
          have h1' : HasFDerivAt (fun w : ℂ => (-2 : ℝ) • w.im) ((-2 : ℝ) • Complex.imCLM) 0 :=
            Complex.imCLM.hasFDerivAt.const_smul (-2 : ℝ)
          simpa [smul_eq_mul] using h1'
        have hstar : HasFDerivAt (fun w => star (ψ w)) (fderiv ℝ (fun w => star (ψ w)) 0) 0 :=
          (Complex.conjCLE.differentiableAt.comp 0 (hψ_at0.restrictScalars ℝ)).hasFDerivAt
        have hsm : HasFDerivAt (fun w : ℂ => (-2 * w.im) • star (ψ w))
            ((-2 * (0 : ℂ).im) • fderiv ℝ (fun w => star (ψ w)) 0 +
              ((-2 : ℝ) • Complex.imCLM).smulRight (star (ψ 0))) 0 :=
          him.smul hstar
        simpa [Complex.real_smul] using hsm
      have hs2 : HasFDerivAt (fun w : ℂ => ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (-Complex.I * star (deriv ψ w)))
          ((1 - ‖(0 : ℂ)‖ ^ 2) • (((-Complex.I : ℂ) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (deriv ψ) 0)))) +
            (0 : ℂ →L[ℝ] ℝ).smulRight (-Complex.I * star (deriv ψ 0))) 0 := by
        have h1m : HasFDerivAt (fun w : ℂ => (1 : ℝ) - ‖w‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
          simpa using (hasFDerivAt_const (1 : ℝ) (0 : ℂ)).fun_sub hnorm2_d0
        have hsd : HasFDerivAt (fun w => -Complex.I * star (deriv ψ w))
            ((-Complex.I : ℂ) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (deriv ψ) 0))) 0 := by
          have hbase : HasFDerivAt (fun w => star (deriv ψ w))
              (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (deriv ψ) 0)) 0 :=
            Complex.conjCLE.hasFDerivAt.comp 0 (hdψ_at0.restrictScalars ℝ).hasFDerivAt
          have hmul := (hasFDerivAt_const (-Complex.I) (0 : ℂ)).fun_mul hbase
          refine hmul.congr_fderiv ?_
          ext v; simp [smul_eq_mul]
        have hsm : HasFDerivAt (fun w : ℂ => (1 - ‖w‖ ^ 2) • (-Complex.I * star (deriv ψ w)))
            ((1 - ‖(0 : ℂ)‖ ^ 2) • (((-Complex.I : ℂ) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (deriv ψ) 0)))) +
              (0 : ℂ →L[ℝ] ℝ).smulRight (-Complex.I * star (deriv ψ 0))) 0 :=
          h1m.smul hsd
        simpa [Complex.real_smul] using hsm
      have htot := ((hasFDerivAt_const ((-2 : ℂ) * Complex.I) (0 : ℂ)).fun_add hs1).fun_add hs2
      have ⟨_, hdI⟩ := fderiv_real_of_holo hdψ_at0
      change fderiv ℝ (fun w => (-2 : ℂ) * Complex.I + (((-2 * w.im : ℝ) : ℂ) * star (ψ w)) +
          ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (-Complex.I * star (deriv ψ w))) 0 Complex.I = _
      rw [htot.fderiv]
      simp [hdI, Complex.real_smul, sub_eq_add_neg]
      rw [← mul_assoc, Complex.I_mul_I]; ring
    -- Helper: derivative of `dotC (u w) (v w)`
    have hdot_deriv : ∀ (u v : ℂ → ℂ), DifferentiableAt ℝ u 0 → DifferentiableAt ℝ v 0 →
        ∀ dir : ℂ, fderiv ℝ (fun w => dotC (u w) (v w)) 0 dir =
          dotC (fderiv ℝ u 0 dir) (v 0) + dotC (u 0) (fderiv ℝ v 0 dir) := by
      intro u v hu hv dir
      have hre_u : HasFDerivAt (fun w => (u w).re) (Complex.reCLM.comp (fderiv ℝ u 0)) 0 :=
        Complex.reCLM.hasFDerivAt.comp 0 hu.hasFDerivAt
      have him_u : HasFDerivAt (fun w => (u w).im) (Complex.imCLM.comp (fderiv ℝ u 0)) 0 :=
        Complex.imCLM.hasFDerivAt.comp 0 hu.hasFDerivAt
      have hre_v : HasFDerivAt (fun w => (v w).re) (Complex.reCLM.comp (fderiv ℝ v 0)) 0 :=
        Complex.reCLM.hasFDerivAt.comp 0 hv.hasFDerivAt
      have him_v : HasFDerivAt (fun w => (v w).im) (Complex.imCLM.comp (fderiv ℝ v 0)) 0 :=
        Complex.imCLM.hasFDerivAt.comp 0 hv.hasFDerivAt
      have htot := (hre_u.fun_mul hre_v).fun_add (him_u.fun_mul him_v)
      have hdot_eq : (fun w => dotC (u w) (v w)) = fun w => (u w).re * (v w).re + (u w).im * (v w).im := rfl
      rw [hdot_eq, htot.fderiv]
      simp [dotC]; ring
    have hdot1_diff : DifferentiableAt ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (q1 w)) 0 := by
      refine (differentiableAt_const _).fun_mul ?_
      exact ((Complex.reCLM.differentiableAt.comp 0 hq_at0).fun_mul
        (Complex.reCLM.differentiableAt.comp 0 hq1_at0)).fun_add
        ((Complex.imCLM.differentiableAt.comp 0 hq_at0).fun_mul
          (Complex.imCLM.differentiableAt.comp 0 hq1_at0))
    have hdotI_diff : DifferentiableAt ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (qI w)) 0 := by
      refine (differentiableAt_const _).fun_mul ?_
      exact ((Complex.reCLM.differentiableAt.comp 0 hq_at0).fun_mul
        (Complex.reCLM.differentiableAt.comp 0 hqI_at0)).fun_add
        ((Complex.imCLM.differentiableAt.comp 0 hq_at0).fun_mul
          (Complex.imCLM.differentiableAt.comp 0 hqI_at0))
    have hfd_tot :
        divC (fun w => ((-(1 / 8 : ℝ) * dotC (qField G w) (q1 w) : ℝ) : ℂ) +
          ((-(1 / 8 : ℝ) * dotC (qField G w) (qI w) : ℝ) : ℂ) * Complex.I) 0 =
        -(1 / 8 : ℝ) * (dotC (fderiv ℝ (qField G) 0 1) (q1 0) + dotC (qField G 0) (fderiv ℝ q1 0 1)) +
        -(1 / 8 : ℝ) * (dotC (fderiv ℝ (qField G) 0 Complex.I) (qI 0) + dotC (qField G 0) (fderiv ℝ qI 0 Complex.I)) := by
      have ha : HasFDerivAt (fun w => ((-(1 / 8 : ℝ) * dotC (qField G w) (q1 w) : ℝ) : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (q1 w)) 0)) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp 0 hdot1_diff.hasFDerivAt
      have hb : HasFDerivAt (fun w => ((-(1 / 8 : ℝ) * dotC (qField G w) (qI w) : ℝ) : ℂ) * Complex.I)
          ((Complex.ofRealCLM.comp (fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (qI w)) 0)).smulRight Complex.I) 0 := by
        have h1 : HasFDerivAt (fun w => ((-(1 / 8 : ℝ) * dotC (qField G w) (qI w) : ℝ) : ℂ))
            (Complex.ofRealCLM.comp (fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (qI w)) 0)) 0 :=
          Complex.ofRealCLM.hasFDerivAt.comp 0 hdotI_diff.hasFDerivAt
        refine (h1.mul_const Complex.I).congr_fderiv ?_
        ext v; simp [mul_comm]
      have hadd := (ha.fun_add hb).fderiv
      have hc1 : fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (q1 w)) 0 1 =
          -(1 / 8 : ℝ) * fderiv ℝ (fun w => dotC (qField G w) (q1 w)) 0 1 := by
        have hd : DifferentiableAt ℝ (fun w => dotC (qField G w) (q1 w)) 0 :=
          ((Complex.reCLM.differentiableAt.comp 0 hq_at0).fun_mul
            (Complex.reCLM.differentiableAt.comp 0 hq1_at0)).fun_add
            ((Complex.imCLM.differentiableAt.comp 0 hq_at0).fun_mul
              (Complex.imCLM.differentiableAt.comp 0 hq1_at0))
        have h1' : HasFDerivAt (fun w => (-(1 / 8 : ℝ)) • dotC (qField G w) (q1 w))
            ((-(1 / 8 : ℝ)) • fderiv ℝ (fun w => dotC (qField G w) (q1 w)) 0) 0 :=
          hd.hasFDerivAt.const_smul (-(1 / 8 : ℝ))
        have h2' : HasFDerivAt (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (q1 w))
            ((-(1 / 8 : ℝ)) • fderiv ℝ (fun w => dotC (qField G w) (q1 w)) 0) 0 := by
          simpa [smul_eq_mul] using h1'
        rw [h2'.fderiv]; simp
      have hcI : fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (qI w)) 0 Complex.I =
          -(1 / 8 : ℝ) * fderiv ℝ (fun w => dotC (qField G w) (qI w)) 0 Complex.I := by
        have hd : DifferentiableAt ℝ (fun w => dotC (qField G w) (qI w)) 0 :=
          ((Complex.reCLM.differentiableAt.comp 0 hq_at0).fun_mul
            (Complex.reCLM.differentiableAt.comp 0 hqI_at0)).fun_add
            ((Complex.imCLM.differentiableAt.comp 0 hq_at0).fun_mul
              (Complex.imCLM.differentiableAt.comp 0 hqI_at0))
        have h1' : HasFDerivAt (fun w => (-(1 / 8 : ℝ)) • dotC (qField G w) (qI w))
            ((-(1 / 8 : ℝ)) • fderiv ℝ (fun w => dotC (qField G w) (qI w)) 0) 0 :=
          hd.hasFDerivAt.const_smul (-(1 / 8 : ℝ))
        have h2' : HasFDerivAt (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (qI w))
            ((-(1 / 8 : ℝ)) • fderiv ℝ (fun w => dotC (qField G w) (qI w)) 0) 0 := by
          simpa [smul_eq_mul] using h1'
        rw [h2'.fderiv]; simp
      rw [divC, hadd]
      have hre1 : ((Complex.ofRealCLM.comp (fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (q1 w)) 0) +
          (Complex.ofRealCLM.comp (fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (qI w)) 0)).smulRight Complex.I) 1).re =
          fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (q1 w)) 0 1 := by simp
      have himI : ((Complex.ofRealCLM.comp (fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (q1 w)) 0) +
          (Complex.ofRealCLM.comp (fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (qI w)) 0)).smulRight Complex.I) Complex.I).im =
          fderiv ℝ (fun w => -(1 / 8 : ℝ) * dotC (qField G w) (qI w)) 0 Complex.I := by simp
      rw [hre1, himI, hc1, hcI, hdot_deriv (qField G) q1 hq_at0 hq1_at0 1,
        hdot_deriv (qField G) qI hq_at0 hqI_at0 Complex.I]
    rw [hfd_tot, hq0, hq1_0, hqI_0, hq1_d1, hqI_dI, hψ0]
    have hq1_val : q1 0 = -2 + 2 * star B := by
      simp [q1, hdψ0, map_ofNat]
    have hqI_val : qI 0 = -2 * Complex.I + (-Complex.I * (2 * star B)) := by
      simp [qI, hdψ0, map_ofNat]
    rw [hq1_val, hqI_val, Complex.sq_norm, Complex.normSq_apply]
    simp only [dotC, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, m]
    ring
  -- 7. Compute `divC (W_disk G) 0 = 6 m + (D² - ‖Z‖²)`!
  have hdivW0 : divC (W_disk G) 0 = 6 * m + (D ^ 2 - ‖Z‖ ^ 2) := by
    have ⟨_, _, hD_sm, hgradL_sm⟩ := contDiffOn_V_disk hG hG'
    have hgradD_sm : ContDiffOn ℝ ∞ (gradC (D_disk G)) (ball 0 1) := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (D_disk G)) (ball 0 1) :=
        hD_sm.fderiv_of_isOpen isOpen_ball (by simp)
      have h1 := Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd)
      have h2 := (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd)).mul
        (contDiffOn_const (c := Complex.I))
      exact h1.add h2
    have hD_at0 : DifferentiableAt ℝ (D_disk G) 0 :=
      (hD_sm.differentiableOn (by simp)).differentiableAt hmem
    have hgradD_at0 : DifferentiableAt ℝ (gradC (D_disk G)) 0 :=
      (hgradD_sm.differentiableOn (by simp)).differentiableAt hmem
    have hgradL_at0 : DifferentiableAt ℝ (gradL G) 0 :=
      (hgradL_sm.differentiableOn (by simp)).differentiableAt hmem
    have hhalf_at0 : DifferentiableAt ℝ (fun w => D_disk G w / 2) (0 : ℂ) := by
      have h1 : DifferentiableAt ℝ (fun w => D_disk G w * (2 : ℝ)⁻¹) (0 : ℂ) :=
        hD_at0.fun_mul (differentiableAt_const _)
      simpa [div_eq_mul_inv] using h1
    have hprod_at0 : DifferentiableAt ℝ (fun w => ((D_disk G w / 2 : ℝ) : ℂ) * gradL G w) (0 : ℂ) :=
      (Complex.ofRealCLM.differentiableAt.comp (0 : ℂ) hhalf_at0).fun_mul hgradL_at0
    change divC (fun w => gradC (D_disk G) w - ((D_disk G w / 2 : ℝ) : ℂ) * gradL G w) 0 = _
    rw [divC_sub hgradD_at0 hprod_at0,
      divC_real_mul hhalf_at0 hgradL_at0, hlapD0, hD0, hdivL0, hgradL0]
    have hgrad_half : gradC (fun w => D_disk G w / 2) 0 = ((1 / 2 : ℝ) : ℂ) * gradC (D_disk G) 0 := by
      have hd : HasFDerivAt (fun w => D_disk G w / 2) ((1 / 2 : ℝ) • fderiv ℝ (D_disk G) 0) 0 := by
        have h1' : HasFDerivAt (fun w => (1 / 2 : ℝ) • D_disk G w) ((1 / 2 : ℝ) • fderiv ℝ (D_disk G) 0) 0 :=
          hD_at0.hasFDerivAt.const_smul (1 / 2 : ℝ)
        simpa [div_eq_inv_mul, smul_eq_mul] using h1'
      apply Complex.ext <;> simp [gradC, hd.fderiv]
    rw [hgrad_half, hgradD0]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [dotC, Z, D, m, sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.star_def, Complex.conj_re, Complex.conj_im, div_eq_mul_inv]
    ring
  exact ⟨hgradL0, hdivL0, hm0, hD0, hgradD0, hnormW0, hdivW0⟩

/-! ### Part 7: Global Pointwise Inequality (2.1) at Every `z₀ ∈ 𝔻` -/

/-- **Pointwise hyperbolic divergence inequality (2.1) at every point `z₀ ∈ 𝔻`.**
For any open, simply connected, proper domain `Ω ⊂neq ℂ` and any biholomorphism `Φ : 𝔻 → Ω`,
at every `z₀ ∈ ball 0 1`:
`(3 / 40) * ‖deriv Φ z₀‖² / (boundaryDist Ω (Φ z₀))² ≤ divC (V_disk Φ) z₀ - ‖V_disk Φ z₀‖²`. -/
theorem pointwise_V_disk_bound {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hΩ_proper : Ω ≠ Set.univ)
    {Φ : ℂ → ℂ} (hΦ_diff : DifferentiableOn ℂ Φ (ball 0 1))
    (hΦ_bij : BijOn Φ (ball 0 1) Ω) (hΦ' : ∀ z ∈ ball (0 : ℂ) 1, deriv Φ z ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (3 / 40 : ℝ) * (‖deriv Φ z₀‖ ^ 2 / (boundaryDist Ω (Φ z₀)) ^ 2) ≤
      divC (V_disk Φ) z₀ - ‖V_disk Φ z₀‖ ^ 2 := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have h1z₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := one_sub_norm_sq_pos hz₀
  -- Step 1: Choose a unit rotation `u` so that `G = Φ ∘ diskAut u z₀` has real nonnegative `x`!
  -- Notice for `M₁ = diskAut 1 z₀` and `G₁ = Φ ∘ M₁`, replacing `M₁(w)` by `M(w) = M₁(u * w)`
  -- multiplies `G''(0) / (4 G'(0))` by `u`!
  let M₁ : ℂ → ℂ := diskAut 1 z₀
  let G₁ : ℂ → ℂ := Φ ∘ M₁
  let c₁ : ℂ := iteratedDeriv 2 G₁ 0 / (4 * deriv G₁ 0)
  let u : ℂ := if c₁ = 0 then 1 else star c₁ / ((‖c₁‖ : ℝ) : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    by_cases hc : c₁ = 0
    · simp [u, hc]
    · simp [u, hc, norm_div, div_self (norm_ne_zero_iff.mpr hc)]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  let M : ℂ → ℂ := diskAut u z₀
  let G : ℂ → ℂ := Φ ∘ M
  have hM_diff : DifferentiableOn ℂ M (ball 0 1) := diskAut_differentiableOn hu_norm hz₀_lt
  have hM_bij : BijOn M (ball 0 1) (ball 0 1) := diskAut_bijOn hu_norm hz₀_lt
  have hM_d0 : deriv M 0 = u * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) := by
    have := (hasDerivAt_diskAut hu_norm hz₀_lt (by simp : ‖(0 : ℂ)‖ < 1)).deriv
    simpa [M] using this
  have hM_d0_norm : ‖deriv M 0‖ = 1 - ‖z₀‖ ^ 2 := by
    rw [hM_d0, norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg h1z₀_pos.le]
  have hM_d0_pos : 0 < ‖deriv M 0‖ ^ 2 := by rw [hM_d0_norm]; positivity
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) :=
    hΦ_diff.comp hM_diff hM_bij.mapsTo
  have hG_bij : BijOn G (ball 0 1) Ω := hΦ_bij.comp hM_bij
  have hG' : ∀ w ∈ ball (0 : ℂ) 1, deriv G w ≠ 0 :=
    DualSmale.Proofs.deriv_ne_zero_of_injOn isOpen_ball hG_diff hG_bij.injOn
  have hG0 : G 0 = Φ z₀ := by simp [G, M, diskAut_zero]
  have hG_d0 : deriv G 0 = deriv Φ z₀ * deriv M 0 := by
    have h1 := (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
    have h2 := (hM_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hM0 : M 0 = z₀ := diskAut_zero u z₀
    rw [← hM0] at h1
    have hcomp := (h1.comp 0 h2).deriv
    simpa [G, hM0] using hcomp
  -- Check `iteratedDeriv 2 G 0 / (4 * deriv G 0) = (‖c₁‖ : ℂ)`!
  have hG_eq_G1 : ∀ w, G w = G₁ (u * w) := by
    intro w; simp [G, G₁, M, M₁, diskAut, mul_assoc]
  have hG_d1_G1 : ∀ w ∈ ball (0 : ℂ) 1, deriv G w = u * deriv G₁ (u * w) := by
    intro w hw
    have huw : u * w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]; exact mem_ball_zero_iff.mp hw
    have hG1_diff : DifferentiableOn ℂ G₁ (ball 0 1) :=
      hΦ_diff.comp (diskAut_differentiableOn norm_one hz₀_lt) (diskAut_bijOn norm_one hz₀_lt).mapsTo
    have h1 := (hG1_diff.differentiableAt (isOpen_ball.mem_nhds huw)).hasDerivAt
    have h2 : HasDerivAt (fun ζ : ℂ => u * ζ) u w := by simpa using (hasDerivAt_id w).const_mul u
    have hcomp : HasDerivAt (fun ζ => G₁ (u * ζ)) (deriv G₁ (u * w) * u) w := h1.comp w h2
    have hfun : G = fun ζ => G₁ (u * ζ) := funext hG_eq_G1
    rw [hfun, hcomp.deriv]; ring
  have hG_d2_G1 : iteratedDeriv 2 G 0 = u ^ 2 * iteratedDeriv 2 G₁ 0 := by
    have hmem : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
    have hG1_diff : DifferentiableOn ℂ G₁ (ball 0 1) :=
      hΦ_diff.comp (diskAut_differentiableOn norm_one hz₀_lt) (diskAut_bijOn norm_one hz₀_lt).mapsTo
    have hG1_d1 : DifferentiableAt ℂ (deriv G₁) 0 :=
      (hG1_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt hmem
    have hev : deriv G =ᶠ[𝓝 (0 : ℂ)] fun w => u * deriv G₁ (u * w) :=
      Filter.eventually_of_mem hmem hG_d1_G1
    have h1 : HasDerivAt (deriv G₁) (iteratedDeriv 2 G₁ 0) (u * 0) := by
      simpa [iteratedDeriv_succ] using hG1_d1.hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => u * w) u 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
    have hcomp : HasDerivAt (fun w => u * deriv G₁ (u * w))
        (u * (iteratedDeriv 2 G₁ 0 * u)) 0 := (h1.comp 0 h2).const_mul u
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hcomp.deriv]; ring
  let x : ℝ := ‖c₁‖
  have hx0 : 0 ≤ x := norm_nonneg c₁
  have hx_eq : iteratedDeriv 2 G 0 / (4 * deriv G 0) = (x : ℂ) := by
    have hG1_d0_ne : deriv G₁ 0 ≠ 0 := by
      have hG1_bij : BijOn G₁ (ball 0 1) Ω := hΦ_bij.comp (diskAut_bijOn norm_one hz₀_lt)
      have hG1_diff : DifferentiableOn ℂ G₁ (ball 0 1) :=
        hΦ_diff.comp (diskAut_differentiableOn norm_one hz₀_lt) (diskAut_bijOn norm_one hz₀_lt).mapsTo
      exact DualSmale.Proofs.deriv_ne_zero_of_injOn isOpen_ball hG1_diff hG1_bij.injOn 0 (mem_ball_self zero_lt_one)
    have hdG0_u : deriv G 0 = u * deriv G₁ 0 := by
      simpa using hG_d1_G1 0 (mem_ball_self zero_lt_one)
    rw [hG_d2_G1, hdG0_u]
    have hmul_u : u ^ 2 * iteratedDeriv 2 G₁ 0 / (4 * (u * deriv G₁ 0)) = u * c₁ := by
      dsimp only [c₁]; field_simp [hu_ne, hG1_d0_ne]
    rw [hmul_u]
    by_cases hc : c₁ = 0
    · simp [u, x, hc]
    · dsimp only [u, x]
      rw [if_neg hc]
      have hcc : star c₁ * c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hnorm_ne : ((‖c₁‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      field_simp [hnorm_ne]
      rw [hcc]
      push_cast; ring
  -- Step 2: Conformal pullback identities relating `V_disk Φ` at `z₀` to `V_G` at `0`!
  have hL_inv : ∀ w ∈ ball (0 : ℂ) 1, L_disk Φ (M w) = L_disk G w := by
    intro w hw
    have hMw := hM_bij.mapsTo hw
    have hM'w : deriv M w = u * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / (1 + star z₀ * u * w) ^ 2 :=
      (hasDerivAt_diskAut hu_norm hz₀_lt (mem_ball_zero_iff.mp hw)).deriv
    have hM'_ne : deriv M w ≠ 0 := by
      rw [hM'w]
      exact div_ne_zero (mul_ne_zero hu_ne (Complex.ofReal_ne_zero.mpr h1z₀_pos.ne'))
        (pow_ne_zero 2 (diskAut_denom_ne_zero hu_norm hz₀_lt (mem_ball_zero_iff.mp hw)))
    have hdGw : deriv G w = deriv Φ (M w) * deriv M w := by
      have h1 := (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hMw)).hasDerivAt
      have h2 := (hM_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      exact (h1.comp w h2).deriv
    have hhyp := diskAut_hyperbolic_invariance hu_norm hz₀_lt (mem_ball_zero_iff.mp hw)
    dsimp only [L_disk]
    have hpos1 := one_sub_norm_sq_pos hMw
    have hpos2 := one_sub_norm_sq_pos hw
    have hpos3 : 0 < ‖deriv Φ (M w)‖ := norm_pos_iff.mpr (hΦ' (M w) hMw)
    have hpos4 : 0 < ‖deriv M w‖ := norm_pos_iff.mpr hM'_ne
    have hprod : (1 - ‖M w‖ ^ 2) * ‖deriv Φ (M w)‖ = (1 - ‖w‖ ^ 2) * ‖deriv G w‖ := by
      have hhyp' : (1 - ‖w‖ ^ 2) * ‖deriv M w‖ = 1 - ‖M w‖ ^ 2 := hhyp
      rw [hdGw, norm_mul, ← hhyp']; ring
    rw [← Real.log_mul hpos1.ne' hpos3.ne', ← Real.log_mul hpos2.ne' (norm_pos_iff.mpr (hG' w hw)).ne',
      hprod]
  -- Conformal covariance of `gradL`, `m_disk`, `D_disk`, `W_disk` under `M`:
  have hgradL_inv : ∀ w ∈ ball (0 : ℂ) 1, gradL G w = star (deriv M w) * gradL Φ (M w) := by
    intro w hw
    have hMw := hM_bij.mapsTo hw
    have hL_ev : L_disk G =ᶠ[𝓝 w] (L_disk Φ) ∘ M :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun ζ hζ => (hL_inv ζ hζ).symm
    have hL_diff : DifferentiableAt ℝ (L_disk Φ) (M w) := by
      have hpos := one_sub_norm_sq_pos hMw
      have hnorm2 : DifferentiableAt ℝ (fun ζ : ℂ => ‖ζ‖ ^ 2) (M w) := by
        have : (fun ζ : ℂ => ‖ζ‖ ^ 2) = fun ζ => ζ.re ^ 2 + ζ.im ^ 2 := by
          funext ζ; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
        rw [this]
        exact (Complex.reCLM.differentiableAt.pow 2).fun_add (Complex.imCLM.differentiableAt.pow 2)
      have h1 : DifferentiableAt ℝ (fun ζ : ℂ => Real.log (1 - ‖ζ‖ ^ 2)) (M w) :=
        ((differentiableAt_const (1 : ℝ)).fun_sub hnorm2).log hpos.ne'
      have hdΦ : DifferentiableAt ℂ (deriv Φ) (M w) :=
        (hΦ_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hMw)
      have h2 : DifferentiableAt ℝ (fun ζ : ℂ => Real.log ‖deriv Φ ζ‖) (M w) := by
        have hnz := hΦ' (M w) hMw
        have hlog_at : DifferentiableAt ℂ Complex.log (deriv Φ (M w) / deriv Φ (M w)) := by
          rw [div_self hnz]; exact Complex.differentiableAt_log (Or.inl zero_lt_one)
        have hψ : DifferentiableAt ℂ (Complex.log ∘ fun ζ => deriv Φ ζ / deriv Φ (M w)) (M w) :=
          hlog_at.comp (M w) (hdΦ.div_const (deriv Φ (M w)))
        have hev : (fun ζ => Real.log ‖deriv Φ ζ‖) =ᶠ[𝓝 (M w)]
            fun ζ => (Complex.log (deriv Φ ζ / deriv Φ (M w))).re + Real.log ‖deriv Φ (M w)‖ := by
          filter_upwards [isOpen_ball.mem_nhds hMw] with ζ hζ
          rw [Complex.log_re, norm_div,
            Real.log_div (norm_ne_zero_iff.mpr (hΦ' ζ hζ)) (norm_ne_zero_iff.mpr hnz)]
          ring
        exact ((Complex.reCLM.differentiableAt.comp (M w) (hψ.restrictScalars ℝ)).fun_add
          (differentiableAt_const _)).congr_of_eventuallyEq hev
      exact (h1.fun_add h2).fun_sub (differentiableAt_const _)
    rw [← gradC_L_disk hG_diff hG' hw, gradC_congr hL_ev,
      gradC_comp_holo (hM_diff.differentiableAt (isOpen_ball.mem_nhds hw)) hL_diff,
      gradC_L_disk hΦ_diff hΦ' hMw]
  have hm_inv : ∀ w ∈ ball (0 : ℂ) 1, m_disk G w = m_disk Φ (M w) := by
    intro w hw
    have hMw := hM_bij.mapsTo hw
    have hhyp := diskAut_hyperbolic_invariance hu_norm hz₀_lt (mem_ball_zero_iff.mp hw)
    have hqG : ‖qField G w‖ = (1 - ‖w‖ ^ 2) * ‖gradL G w‖ := by
      rw [qField_eq_mul_gradL hw, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (one_sub_norm_sq_pos hw).le]
    have hqΦ : ‖qField Φ (M w)‖ = (1 - ‖M w‖ ^ 2) * ‖gradL Φ (M w)‖ := by
      rw [qField_eq_mul_gradL hMw, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (one_sub_norm_sq_pos hMw).le]
    rw [m_disk, m_disk, hqG, hqΦ, hgradL_inv w hw, norm_mul, norm_star, ← mul_assoc, hhyp]
  have hD_inv : ∀ w ∈ ball (0 : ℂ) 1, D_disk G w = D_disk Φ (M w) := by
    intro w hw; simp [D_disk, hm_inv w hw]
  have hW_inv : ∀ w ∈ ball (0 : ℂ) 1, W_disk G w = star (deriv M w) * W_disk Φ (M w) := by
    intro w hw
    have hMw := hM_bij.mapsTo hw
    have hD_ev : D_disk G =ᶠ[𝓝 w] (D_disk Φ) ∘ M :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun ζ hζ => hD_inv ζ hζ
    have ⟨_, _, hDΦ_sm, _⟩ := contDiffOn_V_disk hΦ_diff hΦ'
    have hDΦ_at : DifferentiableAt ℝ (D_disk Φ) (M w) :=
      (hDΦ_sm.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hMw)
    have hgradD_inv : gradC (D_disk G) w = star (deriv M w) * gradC (D_disk Φ) (M w) := by
      rw [gradC_congr hD_ev,
        gradC_comp_holo (hM_diff.differentiableAt (isOpen_ball.mem_nhds hw)) hDΦ_at]
    rw [W_disk, W_disk, hgradD_inv, hD_inv w hw, hgradL_inv w hw]
    ring
  -- Pullback of `X_disk`, `U_disk`, `V_disk` under `M`:
  let XG : ℂ → ℂ := fun w => star (deriv M w) * X_disk (M w)
  let UG : ℂ → ℂ := fun w => W_disk G w + ((2 * D_disk G w : ℝ) : ℂ) * XG w
  let VG : ℂ → ℂ := fun w => XG w + ((1 / 30 : ℝ) : ℂ) * UG w
  have hVG_eq : ∀ w ∈ ball (0 : ℂ) 1, VG w = star (deriv M w) * V_disk Φ (M w) := by
    intro w hw
    dsimp only [VG, UG, XG, V_disk, U_disk]
    rw [hW_inv w hw, hD_inv w hw]
    ring
  have hmem0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have ⟨hVΦ_sm, _, _, _⟩ := contDiffOn_V_disk hΦ_diff hΦ'
  have hVΦ_at : DifferentiableAt ℝ (V_disk Φ) z₀ :=
    (hVΦ_sm.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz₀)
  have hdivVG : divC VG 0 = ‖deriv M 0‖ ^ 2 * divC (V_disk Φ) z₀ := by
    have hev : VG =ᶠ[𝓝 (0 : ℂ)] fun w => star (deriv M w) * V_disk Φ (M w) :=
      Filter.eventually_of_mem hmem0 hVG_eq
    rw [divC_congr hev]
    have hM0 : M 0 = z₀ := diskAut_zero u z₀
    have := divC_pullback_holo isOpen_ball (mem_ball_self zero_lt_one) hM_diff (hM0.symm ▸ hVΦ_at)
    simpa [hM0] using this
  have hnormVG : ‖VG 0‖ ^ 2 = ‖deriv M 0‖ ^ 2 * ‖V_disk Φ z₀‖ ^ 2 := by
    have hM0 : M 0 = z₀ := diskAut_zero u z₀
    rw [hVG_eq 0 (mem_ball_self zero_lt_one), hM0, norm_mul, norm_star, mul_pow]
  -- Properties of `XG` at `0`: `‖XG 0‖ = 1` and `divC XG 0 = 2`!
  have hnormXG0 : ‖XG 0‖ = 1 := by
    have hM0 : M 0 = z₀ := diskAut_zero u z₀
    dsimp only [XG]
    rw [hM0, norm_mul, norm_star, hM_d0_norm, norm_X_disk hz₀]
    field_simp [h1z₀_pos.ne']
  have hdivXG0 : divC XG 0 = 2 := by
    have hX_at : DifferentiableAt ℝ X_disk z₀ :=
      (contDiffOn_X_disk.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz₀)
    have hM0 : M 0 = z₀ := diskAut_zero u z₀
    have hpull := divC_pullback_holo isOpen_ball (mem_ball_self zero_lt_one) hM_diff (hM0.symm ▸ hX_at)
    rw [hM0, divC_X_disk hz₀, hM_d0_norm] at hpull
    have hcalc : (1 - ‖z₀‖ ^ 2) ^ 2 * (2 / (1 - ‖z₀‖ ^ 2) ^ 2) = 2 := by
      field_simp [h1z₀_pos.ne']
    simpa [XG, hcalc] using hpull
  -- Step 3: Assemble jets + area bounds + omitted value + `pointwise_hardy_bound` at `w = 0`!
  let g : ℂ → ℂ := fun w => (G w - G 0) / deriv G 0
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    (hG_diff.sub (differentiableOn_const (G 0))).div_const (deriv G 0)
  have hg_inj : InjOn g (ball 0 1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hG0' := hG' 0 (mem_ball_self zero_lt_one)
    dsimp only [g] at heq
    have hsub : G w₁ - G 0 = G w₂ - G 0 := by
      have := congrArg (· * deriv G 0) heq
      simpa [div_mul_cancel₀ _ hG0'] using this
    exact hG_bij.injOn hw₁ hw₂ (by linear_combination hsub)
  have hg0 : g 0 = 0 := by simp [g]
  have hdg0 : deriv g 0 = 1 := by
    have hG0' := hG' 0 (mem_ball_self zero_lt_one)
    have hd := (hG_diff.differentiableAt hmem0).hasDerivAt
    have := ((hd.sub_const (G 0)).div_const (deriv G 0)).deriv
    simpa [g, div_self hG0'] using this
  have hG_d2_g : iteratedDeriv 2 g 0 = iteratedDeriv 2 G 0 / deriv G 0 := by
    have hd1 : ∀ w ∈ ball (0 : ℂ) 1, deriv g w = deriv G w / deriv G 0 := by
      intro w hw
      exact (((hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.sub_const (G 0)).div_const (deriv G 0)).deriv
    have hev : deriv g =ᶠ[𝓝 (0 : ℂ)] fun w => deriv G w / deriv G 0 :=
      Filter.eventually_of_mem hmem0 hd1
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hd := ((hG_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt hmem0).hasDerivAt
    simpa [iteratedDeriv_succ] using (hd.div_const (deriv G 0)).deriv
  -- Connect `g`'s reciprocal coefficients `(x_g, k, v)` to our `x : ℝ`, `b`, `B`, `Z`!
  set h := recipMap g
  set k : ℂ := iteratedDeriv 2 h 0 / 2
  set v : ℂ := iteratedDeriv 3 h 0 / 6
  set b : ℂ := iteratedDeriv 3 g 0 / 6
  set B : ℂ := 3 * b - 8 * (x : ℂ) ^ 2
  set Z : ℂ := B - (x : ℂ) ^ 2
  have ⟨hg2_rel, hZ_rel⟩ := recip_taylor_relations hg_diff hg_inj hg0 hdg0
  have hx_recip : -(deriv h 0) / 2 = (x : ℂ) := by
    have h1 : 4 * (-(deriv h 0) / 2) = 4 * (x : ℂ) := by
      rw [← hg2_rel, hG_d2_g]
      have hG0' := hG' 0 (mem_ball_self zero_lt_one)
      have h4 : (4 : ℂ) ≠ 0 := by norm_num
      have := (div_eq_iff (mul_ne_zero h4 hG0')).mp hx_eq
      rw [this]; field_simp [hG0']
    linear_combination h1 / 4
  have hZ_eq : Z = 3 * ((x : ℂ) ^ 2 - k) := by
    dsimp only [Z, B, b, k, h]
    rw [← hx_recip]
    exact hZ_rel
  -- First area bound (3.1):
  have harea1 : 3 * ‖k - (x : ℂ) ^ 2‖ ^ 2 + 5 * ‖v + (x : ℂ) * (k - (x : ℂ) ^ 2)‖ ^ 2 ≤
      4 * (1 - ‖(x : ℂ)‖ ^ 2) := by
    have ha := area_bound_3_1 hg_diff hg_inj hg0 hdg0
    dsimp only at ha
    have hx_recip' : -(deriv (recipMap g) 0) / 2 = (x : ℂ) := hx_recip
    rw [hx_recip'] at ha
    exact ha
  -- Nearest boundary point `p ∈ frontier Ω`, omitted value `w = (p - G 0) / deriv G 0`:
  have hG0_mem : G 0 ∈ Ω := hG_bij.mapsTo (mem_ball_self zero_lt_one)
  obtain ⟨p, _, hp_not, hp_dist⟩ := exists_nearest_frontier_point hΩ_open hΩ_sc hΩ_proper hG0_mem
  have hG0' := hG' 0 (mem_ball_self zero_lt_one)
  let w_omit : ℂ := (p - G 0) / deriv G 0
  have hw_ne : w_omit ≠ 0 := by
    refine div_ne_zero ?_ hG0'
    intro hsub
    have : p = G 0 := sub_eq_zero.mp hsub
    exact hp_not (this ▸ hG0_mem)
  have hw_omit : w_omit ∉ g '' ball 0 1 := by
    rintro ⟨ζ, hζ, hgζ⟩
    dsimp only [g, w_omit] at hgζ
    have hsub : G ζ - G 0 = p - G 0 := by
      have := congrArg (· * deriv G 0) hgζ
      simpa [div_mul_cancel₀ _ hG0'] using this
    have : G ζ = p := by linear_combination hsub
    exact hp_not (this ▸ hG_bij.mapsTo hζ)
  -- Second area bound (3.1) at `r = x + 1 / (2 * w_omit)`:
  have ⟨harea2_raw, hR_raw⟩ := omitted_value_area_bound hg_diff hg_inj hg0 hdg0 hw_ne hw_omit
  set r : ℂ := (x : ℂ) + 1 / (2 * w_omit)
  have hx_recip' : -(deriv (recipMap g) 0) / 2 = (x : ℂ) := hx_recip
  have harea2 : 3 * ‖k - r ^ 2‖ ^ 2 + 5 * ‖v + r * (k - r ^ 2)‖ ^ 2 ≤ 4 * (1 - ‖r‖ ^ 2) := by
    rw [show -(deriv (recipMap g) 0) / 2 = (x : ℂ) from hx_recip'] at harea2_raw
    exact harea2_raw
  have hR_eq : ‖(x : ℂ) - r‖ = (‖deriv G 0‖ / 2) / boundaryDist Ω (G 0) := by
    have h1 : ‖(x : ℂ) - r‖ = 1 / (2 * ‖w_omit‖) := by
      rw [show -(deriv (recipMap g) 0) / 2 = (x : ℂ) from hx_recip'] at hR_raw
      exact hR_raw
    have hw_norm : ‖w_omit‖ = boundaryDist Ω (G 0) / ‖deriv G 0‖ := by
      dsimp only [w_omit]
      rw [norm_div, ← dist_eq_norm, dist_comm, hp_dist]
    have hbd_pos : 0 < boundaryDist Ω (G 0) :=
      boundaryDist_pos hΩ_open hΩ_sc hΩ_proper hG0_mem
    have hG0'_pos : 0 < ‖deriv G 0‖ := norm_pos_iff.mpr hG0'
    rw [h1, hw_norm]
    field_simp [hbd_pos.ne', hG0'_pos.ne']
  -- Step 4: Local jets at `0` for `G` + `divC VG 0 - ‖VG 0‖²`!
  have ⟨hgradL0, _, _, hD0, hgradD0, hnormW0, hdivW0⟩ := local_jets_at_zero hG_diff hG' hx_eq
  have ⟨_, hWG_sm, hDG_sm, _⟩ := contDiffOn_V_disk hG_diff hG'
  have hWG_at0 : DifferentiableAt ℝ (W_disk G) 0 :=
    (hWG_sm.differentiableOn (by simp)).differentiableAt hmem0
  have hDG_at0 : DifferentiableAt ℝ (D_disk G) 0 :=
    (hDG_sm.differentiableOn (by simp)).differentiableAt hmem0
  have hXG_at0 : DifferentiableAt ℝ XG 0 := by
    have hdM : DifferentiableAt ℂ (deriv M) 0 :=
      (hM_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt hmem0
    have hX_at : DifferentiableAt ℝ X_disk (M 0) :=
      (contDiffOn_X_disk.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (hM_bij.mapsTo (mem_ball_self zero_lt_one)))
    exact (Complex.conjCLE.differentiableAt.comp 0 (hdM.restrictScalars ℝ)).fun_mul
      (hX_at.comp 0 ((hM_diff.differentiableAt hmem0).restrictScalars ℝ))
  have hUG_at0 : DifferentiableAt ℝ UG 0 :=
    hWG_at0.fun_add ((Complex.ofRealCLM.differentiableAt.comp 0
      ((differentiableAt_const (2 : ℝ)).fun_mul hDG_at0)).fun_mul hXG_at0)
  have hdivUG0 : divC UG 0 - 2 * dotC (XG 0) (UG 0) =
      divC (W_disk G) 0 + D_disk G 0 * dotC (XG 0) (gradL G 0) := by
    have h2DX_at0 : DifferentiableAt ℝ (fun w => ((2 * D_disk G w : ℝ) : ℂ) * XG w) 0 :=
      (Complex.ofRealCLM.differentiableAt.comp 0
        ((differentiableAt_const (2 : ℝ)).fun_mul hDG_at0)).fun_mul hXG_at0
    have hdivU : divC UG 0 = divC (W_disk G) 0 + (2 * D_disk G 0) * divC XG 0 +
        dotC (gradC (fun w => 2 * D_disk G w) 0) (XG 0) := by
      dsimp only [UG]
      rw [divC_add hWG_at0 h2DX_at0,
        divC_real_mul ((differentiableAt_const (2 : ℝ)).fun_mul hDG_at0) hXG_at0]
      ring
    have hgrad2D : gradC (fun w => 2 * D_disk G w) 0 = (2 : ℂ) * gradC (D_disk G) 0 := by
      have hd : HasFDerivAt (fun w => 2 * D_disk G w) ((2 : ℝ) • fderiv ℝ (D_disk G) 0) 0 :=
        hDG_at0.hasFDerivAt.const_smul (2 : ℝ)
      apply Complex.ext <;> simp [gradC, hd.fderiv]
    have hdot_expand : dotC (XG 0) (UG 0) =
        dotC (XG 0) (W_disk G 0) + (2 * D_disk G 0) * ‖XG 0‖ ^ 2 := by
      dsimp only [UG]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [dotC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have hdot_W : dotC (XG 0) (W_disk G 0) =
        dotC (XG 0) (gradC (D_disk G) 0) - (D_disk G 0 / 2) * dotC (XG 0) (gradL G 0) := by
      rw [W_disk]
      simp only [dotC, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have hdot_2D : dotC ((2 : ℂ) * gradC (D_disk G) 0) (XG 0) =
        2 * dotC (XG 0) (gradC (D_disk G) 0) := by
      simp only [dotC, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero, add_zero]
      ring
    rw [hdivU, hgrad2D, hdot_2D, hdot_expand, hdot_W, hdivXG0, hnormXG0]
    ring
  have hdivVG_expand : divC VG 0 - ‖VG 0‖ ^ 2 =
      1 + (1 / 30 : ℝ) * (divC UG 0 - 2 * dotC (XG 0) (UG 0)) - (1 / 900 : ℝ) * ‖UG 0‖ ^ 2 := by
    have h1 : divC VG 0 = divC XG 0 + (1 / 30 : ℝ) * divC UG 0 := by
      dsimp only [VG]
      rw [divC_add hXG_at0 ((differentiableAt_const _).fun_mul hUG_at0),
        divC_real_const_mul (1 / 30 : ℝ) hUG_at0]
    have h2 : ‖VG 0‖ ^ 2 = ‖XG 0‖ ^ 2 + (2 / 30 : ℝ) * dotC (XG 0) (UG 0) +
        (1 / 900 : ℝ) * ‖UG 0‖ ^ 2 := by
      dsimp only [VG]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [dotC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [h1, h2, hdivXG0, hnormXG0]
    ring
  -- Check hypotheses of `pointwise_hardy_bound` (dividing by `4`!):
  have ⟨hD_nn, _, hx1, hZ12⟩ := area1_basic hx0 harea1
  have hXL : -x ≤ dotC (XG 0) (gradL G 0) / 4 := by
    have hcs := neg_norm_mul_le_dotC (XG 0) (gradL G 0)
    have hnormL : ‖gradL G 0‖ = 4 * x := by
      rw [hgradL0, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hx0]
    rw [hnormXG0, hnormL, one_mul] at hcs
    linarith
  have hnormU_sq : ‖UG 0‖ ^ 2 / 4 ≤ 21 * (1 - x ^ 2) / 4 := by
    have hU_le : ‖UG 0‖ / 2 ≤ ‖W_disk G 0‖ / 2 + (1 - x ^ 2) := by
      have htri : ‖UG 0‖ ≤ ‖W_disk G 0‖ + ‖((2 * D_disk G 0 : ℝ) : ℂ) * XG 0‖ :=
        norm_add_le _ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnormXG0, mul_one, hD0,
        abs_of_nonneg (by linarith : 0 ≤ 2 * (1 - x ^ 2))] at htri
      linarith
    have hW_half : ‖W_disk G 0‖ / 2 = (x / 2) * ‖Z + ((1 - x ^ 2 : ℝ) : ℂ)‖ := by
      rw [hnormW0, abs_of_nonneg hx0]; ring
    have hU_bd := norm_U_sq_bound hx0 hx1 hD_nn (by ring) (by rw [← hZ_eq] at hZ12; exact hZ12)
      hW_half (by positivity) hU_le
    linarith [show (‖UG 0‖ / 2) ^ 2 = ‖UG 0‖ ^ 2 / 4 by ring]
  have hdivW_eq : divC (W_disk G) 0 / 4 =
      (3 / 2 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * ((1 - x ^ 2) ^ 2 - ‖3 * ((x : ℂ) ^ 2 - k)‖ ^ 2) := by
    rw [hdivW0, ← hZ_eq]; ring
  have hpt := pointwise_hardy_bound hx0 harea1 harea2 hdivW_eq (divU_sub := (divC UG 0 - 2 * dotC (XG 0) (UG 0)) / 4)
    (by rw [hdivUG0, hD0]; ring) hXL hnormU_sq
  have hVG_ge : (3 / 40 : ℝ) * (‖deriv G 0‖ ^ 2 / (boundaryDist Ω (G 0)) ^ 2) ≤
      divC VG 0 - ‖VG 0‖ ^ 2 := by
    have h4R : 4 * ‖(x : ℂ) - r‖ ^ 2 = ‖deriv G 0‖ ^ 2 / (boundaryDist Ω (G 0)) ^ 2 := by
      rw [hR_eq]; ring
    have h4lhs : divC VG 0 - ‖VG 0‖ ^ 2 =
        4 * ((1 / 4 : ℝ) + (1 / 30 : ℝ) * ((divC UG 0 - 2 * dotC (XG 0) (UG 0)) / 4) -
          (1 / 900 : ℝ) * (‖UG 0‖ ^ 2 / 4)) := by
      rw [hdivVG_expand]; ring
    rw [h4lhs, ← h4R]
    linarith
  rw [hdivVG, hnormVG, hG0, hG_d0, norm_mul, mul_pow] at hVG_ge
  have hfac_lhs :
      (3 / 40 : ℝ) * (‖deriv Φ z₀‖ ^ 2 * ‖deriv M 0‖ ^ 2 / boundaryDist Ω (Φ z₀) ^ 2) =
        ‖deriv M 0‖ ^ 2 * ((3 / 40 : ℝ) * (‖deriv Φ z₀‖ ^ 2 / boundaryDist Ω (Φ z₀) ^ 2)) := by
    ring
  have hfac_rhs :
      ‖deriv M 0‖ ^ 2 * divC (V_disk Φ) z₀ - ‖deriv M 0‖ ^ 2 * ‖V_disk Φ z₀‖ ^ 2 =
        ‖deriv M 0‖ ^ 2 * (divC (V_disk Φ) z₀ - ‖V_disk Φ z₀‖ ^ 2) := by
    ring
  rw [hfac_lhs, hfac_rhs] at hVG_ge
  exact le_of_mul_le_mul_left hVG_ge hM_d0_pos

end PlanarHardy.Proofs
