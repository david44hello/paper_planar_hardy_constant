-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise Algebraic and Polynomial Core (Sections 3–4 of the paper)

Elementary real and complex inequalities turning the two truncated area bounds (3.1)
into the coefficient gain (3.2), the combined saving (3.3), the bound `|U|² ≤ 21 D / 4`,
and the pointwise hyperbolic divergence inequality `div V - |V|² ≥ (3/40) R²` (2.1),
including at `D = 0`.
-/

namespace PlanarHardy.Proofs

/-- From the first truncated area bound (3.1), derive `0 ≤ D`, `m ≤ 1`, `x ≤ 1`,
and `‖Z‖² ≤ 12 D`, where `m = x²`, `D = 1 - m`, and `Z = 3 (x² - k)`. -/
theorem area1_basic {x : ℝ} (hx : 0 ≤ x) {k v : ℂ}
    (harea1 : 3 * ‖k - (x : ℂ) ^ 2‖ ^ 2 + 5 * ‖v + (x : ℂ) * (k - (x : ℂ) ^ 2)‖ ^ 2 ≤
      4 * (1 - ‖(x : ℂ)‖ ^ 2)) :
    let m : ℝ := x ^ 2
    let D : ℝ := 1 - m
    let Z : ℂ := 3 * ((x : ℂ) ^ 2 - k)
    0 ≤ D ∧ m ≤ 1 ∧ x ≤ 1 ∧ ‖Z‖ ^ 2 ≤ 12 * D := by
  intro m D Z
  have hnorm_x : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hZ_norm : ‖Z‖ ^ 2 = 9 * ‖k - (x : ℂ) ^ 2‖ ^ 2 := by
    have hZeq : Z = (-3 : ℂ) * (k - (x : ℂ) ^ 2) := by
      dsimp only [Z]; ring
    rw [hZeq, norm_mul, norm_neg, Complex.norm_ofNat]
    ring
  rw [hnorm_x] at harea1
  have hD : 0 ≤ D := by
    dsimp only [D, m]
    nlinarith [sq_nonneg ‖k - (x : ℂ) ^ 2‖, sq_nonneg ‖v + (x : ℂ) * (k - (x : ℂ) ^ 2)‖]
  have hm : m ≤ 1 := by dsimp only [D, m] at hD ⊢; linarith
  have hx1 : x ≤ 1 := by
    have : x ^ 2 ≤ 1 := hm
    nlinarith
  have hZ : ‖Z‖ ^ 2 ≤ 12 * D := by
    dsimp only [D, m]
    nlinarith [sq_nonneg ‖v + (x : ℂ) * (k - (x : ℂ) ^ 2)‖, hZ_norm]
  exact ⟨hD, hm, hx1, hZ⟩

/-- From the second truncated area bound (3.1) at `r`, derive `0 ≤ h` and
`‖v‖² ≤ 32 h / 15`, where `h = 1 - ‖r‖²`. -/
theorem area2_v_bound {k v r : ℂ}
    (harea2 : 3 * ‖k - r ^ 2‖ ^ 2 + 5 * ‖v + r * (k - r ^ 2)‖ ^ 2 ≤ 4 * (1 - ‖r‖ ^ 2)) :
    let h : ℝ := 1 - ‖r‖ ^ 2
    0 ≤ h ∧ ‖v‖ ^ 2 ≤ 32 * h / 15 := by
  intro h
  have hh : 0 ≤ h := by
    dsimp only [h]
    nlinarith [sq_nonneg ‖k - r ^ 2‖, sq_nonneg ‖v + r * (k - r ^ 2)‖]
  have hr2 : ‖r‖ ^ 2 ≤ 1 := by dsimp only [h] at hh; linarith
  set A : ℝ := ‖v + r * (k - r ^ 2)‖
  set B : ℝ := ‖k - r ^ 2‖
  have hv_le : ‖v‖ ≤ A + ‖r‖ * B := by
    have hdecomp : v = (v + r * (k - r ^ 2)) - r * (k - r ^ 2) := by ring
    calc ‖v‖ = ‖(v + r * (k - r ^ 2)) - r * (k - r ^ 2)‖ := by rw [← hdecomp]
      _ ≤ ‖v + r * (k - r ^ 2)‖ + ‖r * (k - r ^ 2)‖ := norm_sub_le _ _
      _ = A + ‖r‖ * B := by rw [norm_mul]
  have hv_sq : ‖v‖ ^ 2 ≤ (A + ‖r‖ * B) ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg r, norm_nonneg (v + r * (k - r ^ 2)),
      norm_nonneg (k - r ^ 2)]
  have hcs : (A + ‖r‖ * B) ^ 2 ≤ (5 * A ^ 2 + 3 * B ^ 2) * (1 / 5 + ‖r‖ ^ 2 / 3) := by
    nlinarith [sq_nonneg (5 * ‖r‖ * A - 3 * B)]
  have hprod : (5 * A ^ 2 + 3 * B ^ 2) * (1 / 5 + ‖r‖ ^ 2 / 3) ≤ 4 * h * (1 / 5 + 1 / 3) := by
    have h53 : 5 * A ^ 2 + 3 * B ^ 2 ≤ 4 * h := by dsimp only [A, B, h]; linarith
    have hnn1 : 0 ≤ 5 * A ^ 2 + 3 * B ^ 2 := by positivity
    have hnn2 : 0 ≤ 1 / 5 + ‖r‖ ^ 2 / 3 := by positivity
    nlinarith
  exact ⟨hh, by linarith⟩

/-- Equation (3.2) of the paper:
`h ≥ ((25 m + 27) / 1080) * ‖Z‖² - 3 D / 10`. -/
theorem coeff_gain_3_2 {x : ℝ} (hx : 0 ≤ x) {k v r : ℂ}
    (harea1 : 3 * ‖k - (x : ℂ) ^ 2‖ ^ 2 + 5 * ‖v + (x : ℂ) * (k - (x : ℂ) ^ 2)‖ ^ 2 ≤
      4 * (1 - ‖(x : ℂ)‖ ^ 2))
    (harea2 : 3 * ‖k - r ^ 2‖ ^ 2 + 5 * ‖v + r * (k - r ^ 2)‖ ^ 2 ≤ 4 * (1 - ‖r‖ ^ 2)) :
    let m : ℝ := x ^ 2
    let D : ℝ := 1 - m
    let Z : ℂ := 3 * ((x : ℂ) ^ 2 - k)
    let h : ℝ := 1 - ‖r‖ ^ 2
    ((25 * m + 27) / 1080) * ‖Z‖ ^ 2 - 3 * D / 10 ≤ h := by
  intro m D Z h
  have ⟨_, hv2⟩ := area2_v_bound harea2
  have hnorm_x : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hZ_norm : ‖Z‖ ^ 2 = 9 * ‖k - (x : ℂ) ^ 2‖ ^ 2 := by
    have hZeq : Z = (-3 : ℂ) * (k - (x : ℂ) ^ 2) := by dsimp only [Z]; ring
    rw [hZeq, norm_mul, norm_neg, Complex.norm_ofNat]
    ring
  rw [hnorm_x] at harea1
  set a : ℝ := ‖v + (x : ℂ) * (k - (x : ℂ) ^ 2)‖
  set b : ℝ := ‖v‖
  have ha2 : 5 * a ^ 2 ≤ 4 * D - ‖Z‖ ^ 2 / 3 := by
    dsimp only [a, D, m]; linarith
  have htri : x * ‖Z‖ / 3 ≤ a + b := by
    have hident : (x : ℂ) * Z / 3 = v - (v + (x : ℂ) * (k - (x : ℂ) ^ 2)) := by
      dsimp only [Z]; ring
    have hlhs : ‖(x : ℂ) * Z / 3‖ = x * ‖Z‖ / 3 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx,
        Complex.norm_ofNat]
    calc x * ‖Z‖ / 3 = ‖v - (v + (x : ℂ) * (k - (x : ℂ) ^ 2))‖ := by rw [← hident, hlhs]
      _ ≤ ‖v‖ + ‖v + (x : ℂ) * (k - (x : ℂ) ^ 2)‖ := norm_sub_le _ _
      _ = a + b := by dsimp only [a, b]; ring
  have hsq1 : (x * ‖Z‖ / 3) ^ 2 ≤ (a + b) ^ 2 := by
    have hnn : 0 ≤ x * ‖Z‖ / 3 := by positivity
    nlinarith
  have hsq2 : (a + b) ^ 2 ≤ 9 / 5 * a ^ 2 + 9 / 4 * b ^ 2 := by
    nlinarith [sq_nonneg (4 * a - 5 * b)]
  have hxm : (x * ‖Z‖ / 3) ^ 2 = m * ‖Z‖ ^ 2 / 9 := by dsimp only [m]; ring
  dsimp only [b] at hsq2
  nlinarith

/-- Exact algebraic identity: `(1 + x)² - ‖x - r‖² = (1 + x)(1 - ‖r‖²) + x ‖1 + r‖²`. -/
theorem one_add_sq_sub_R_sq (x : ℝ) (r : ℂ) :
    (1 + x) ^ 2 - ‖(x : ℂ) - r‖ ^ 2 = (1 + x) * (1 - ‖r‖ ^ 2) + x * ‖(1 : ℂ) + r‖ ^ 2 := by
  have h1 : ‖(x : ℂ) - r‖ ^ 2 = (x - r.re) ^ 2 + r.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
    ring
  have h2 : ‖r‖ ^ 2 = r.re ^ 2 + r.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : ‖(1 : ℂ) + r‖ ^ 2 = (1 + r.re) ^ 2 + r.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  rw [h1, h2, h3]
  ring

/-- Equation (3.3) of the paper:
`-‖Z‖² / 120 + (3 / 40) ((1 + x)² - R²) ≥ -D / 10 + (1 + x) m D / 48`. -/
theorem combined_saving_3_3 {x : ℝ} (hx : 0 ≤ x) {k v r : ℂ}
    (harea1 : 3 * ‖k - (x : ℂ) ^ 2‖ ^ 2 + 5 * ‖v + (x : ℂ) * (k - (x : ℂ) ^ 2)‖ ^ 2 ≤
      4 * (1 - ‖(x : ℂ)‖ ^ 2))
    (harea2 : 3 * ‖k - r ^ 2‖ ^ 2 + 5 * ‖v + r * (k - r ^ 2)‖ ^ 2 ≤ 4 * (1 - ‖r‖ ^ 2)) :
    let m : ℝ := x ^ 2
    let D : ℝ := 1 - m
    let Z : ℂ := 3 * ((x : ℂ) ^ 2 - k)
    let R : ℝ := ‖(x : ℂ) - r‖;
    -D / 10 + (1 + x) * m * D / 48 ≤ -‖Z‖ ^ 2 / 120 + (3 / 40 : ℝ) * ((1 + x) ^ 2 - R ^ 2) := by
  intro m D Z R
  have ⟨hD, hm1, hx1, hZ12⟩ := area1_basic hx harea1
  have hgain := coeff_gain_3_2 hx harea1 harea2
  have hid := one_add_sq_sub_R_sq x r
  set h : ℝ := 1 - ‖r‖ ^ 2
  have hstep1 : (1 + x) * h ≤ (1 + x) ^ 2 - R ^ 2 := by
    dsimp only [R, h]
    rw [hid]
    have : 0 ≤ x * ‖(1 : ℂ) + r‖ ^ 2 := by positivity
    linarith
  have h1x : 0 ≤ 1 + x := by linarith
  have hstep2 :
      -‖Z‖ ^ 2 / 120 + (3 / 40 : ℝ) * (1 + x) * (((25 * m + 27) / 1080) * ‖Z‖ ^ 2 - 3 * D / 10) ≤
        -‖Z‖ ^ 2 / 120 + (3 / 40 : ℝ) * ((1 + x) ^ 2 - R ^ 2) := by
    nlinarith [hgain, hstep1, h1x]
  have hcoeff_neg : -1 / 120 + (3 / 40 : ℝ) * (1 + x) * ((25 * m + 27) / 1080) ≤ 0 := by
    have hm_nonneg : 0 ≤ m := sq_nonneg x
    have hprod : (1 + x) * (25 * m + 27) ≤ 104 := by nlinarith
    linarith
  have hstep3 :
      -D / 10 + (1 + x) * m * D / 48 =
        (-1 / 120 + (3 / 40 : ℝ) * (1 + x) * ((25 * m + 27) / 1080)) * (12 * D) -
          (3 / 40 : ℝ) * (1 + x) * (3 * D / 10) := by ring
  have hstep4 :
      (-1 / 120 + (3 / 40 : ℝ) * (1 + x) * ((25 * m + 27) / 1080)) * (12 * D) ≤
        (-1 / 120 + (3 / 40 : ℝ) * (1 + x) * ((25 * m + 27) / 1080)) * ‖Z‖ ^ 2 := by
    nlinarith [hcoeff_neg, hZ12]
  linarith

/-- Suppose `0 ≤ x ≤ 1`, `0 ≤ D`, `x² + D = 1`, `‖Z‖² ≤ 12 D` and
`normW = (x/2) ‖Z + D‖`. If `0 ≤ normU ≤ normW + D`, then `normU² ≤ 21 D / 4`.
The application uses the triangle inequality on `U = W + 2 D X` for the upper bound. -/
theorem norm_U_sq_bound {x D : ℝ} {Z : ℂ} {normW normU : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hD : 0 ≤ D) (hxm : x ^ 2 + D = 1)
    (hZ12 : ‖Z‖ ^ 2 ≤ 12 * D)
    (hW : normW = (x / 2) * ‖Z + (D : ℂ)‖)
    (hU_nonneg : 0 ≤ normU) (hU : normU ≤ normW + D) :
    normU ^ 2 ≤ 21 * D / 4 := by
  have hZD : ‖Z + (D : ℂ)‖ ≤ ‖Z‖ + D := by
    calc ‖Z + (D : ℂ)‖ ≤ ‖Z‖ + ‖(D : ℂ)‖ := norm_add_le _ _
      _ = ‖Z‖ + D := by rw [Complex.norm_real, Real.norm_of_nonneg hD]
  set A : ℝ := (x / 2) * ‖Z‖
  set B : ℝ := (3 / 2) * D
  have hU_le : normU ≤ A + B := by
    have hW_le : normW ≤ (x / 2) * (‖Z‖ + D) := by rw [hW]; nlinarith
    have h3 : (x / 2) * D + D ≤ B := by dsimp only [B]; nlinarith
    dsimp only [A]
    linarith
  have hAB : (A + B) ^ 2 ≤ (7 / 4 : ℝ) * A ^ 2 + (7 / 3 : ℝ) * B ^ 2 := by
    nlinarith [sq_nonneg (3 * A - 4 * B)]
  have hA2 : A ^ 2 ≤ 3 * x ^ 2 * D := by
    dsimp only [A]
    have : (x / 2 * ‖Z‖) ^ 2 = (x ^ 2 / 4) * ‖Z‖ ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg x, hZ12]
  have hB2 : B ^ 2 = (9 / 4 : ℝ) * D ^ 2 := by dsimp only [B]; ring
  have hsum : (7 / 4 : ℝ) * A ^ 2 + (7 / 3 : ℝ) * B ^ 2 ≤ 21 * D / 4 := by
    have : (7 / 4 : ℝ) * (3 * x ^ 2 * D) + (7 / 3 : ℝ) * ((9 / 4 : ℝ) * D ^ 2) =
        (21 * D / 4) * (x ^ 2 + D) := by ring
    rw [hxm, mul_one] at this
    nlinarith
  have hU2 : normU ^ 2 ≤ (A + B) ^ 2 := by
    have : 0 ≤ A + B := by dsimp only [A, B]; positivity
    nlinarith
  linarith

/-- Strict positivity of the quartic `93 - 127 x - 25 x² + 40 x³ + 25 x⁴` on `[0, 1]`
via `s = 1 - x` and discriminant `(-43)² - 4 · 6 · 105 = -671 < 0`. -/
theorem quartic_pos_on_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < 93 - 127 * x - 25 * x ^ 2 + 40 * x ^ 3 + 25 * x ^ 4 := by
  set s : ℝ := 1 - x
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  have hpoly : 93 - 127 * x - 25 * x ^ 2 + 40 * x ^ 3 + 25 * x ^ 4 =
      (6 - 43 * s + 105 * s ^ 2) + 140 * s ^ 2 * (1 - s) + 25 * s ^ 4 := by
    dsimp only [s]; ring
  have hquad : 0 < 6 - 43 * s + 105 * s ^ 2 := by
    nlinarith [sq_nonneg (210 * s - 43)]
  have htail1 : 0 ≤ 140 * s ^ 2 * (1 - s) := by
    have : 0 ≤ 1 - s := by linarith
    positivity
  have htail2 : 0 ≤ 25 * s ^ 4 := by positivity
  linarith

/-- Master pointwise divergence inequality (2.1) of the paper (in hyperbolic normalization,
so the Euclidean factor `ρ = 4 / (1 - |z|²)²` has been divided out):
`1/4 + (1/30) (div U - 2 X · U) - (1/900) |U|² ≥ (3/40) R²`, including when `D = 0`. -/
theorem pointwise_hardy_bound {x : ℝ} (hx : 0 ≤ x) {k v r : ℂ}
    (harea1 : 3 * ‖k - (x : ℂ) ^ 2‖ ^ 2 + 5 * ‖v + (x : ℂ) * (k - (x : ℂ) ^ 2)‖ ^ 2 ≤
      4 * (1 - ‖(x : ℂ)‖ ^ 2))
    (harea2 : 3 * ‖k - r ^ 2‖ ^ 2 + 5 * ‖v + r * (k - r ^ 2)‖ ^ 2 ≤ 4 * (1 - ‖r‖ ^ 2))
    {divW divU_sub normU_sq XL : ℝ}
    (hdivW : divW = (3 / 2 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * ((1 - x ^ 2) ^ 2 - ‖3 * ((x : ℂ) ^ 2 - k)‖ ^ 2))
    (hdivU : divU_sub = divW + (1 - x ^ 2) * XL)
    (hXL : -x ≤ XL)
    (hU : normU_sq ≤ 21 * (1 - x ^ 2) / 4) :
    (3 / 40 : ℝ) * ‖(x : ℂ) - r‖ ^ 2 ≤
      (1 / 4 : ℝ) + (1 / 30 : ℝ) * divU_sub - (1 / 900 : ℝ) * normU_sq := by
  have ⟨hD, hm1, hx1, _⟩ := area1_basic hx harea1
  have hcomb := combined_saving_3_3 hx harea1 harea2
  set m : ℝ := x ^ 2
  set D : ℝ := 1 - m
  set Z : ℂ := 3 * ((x : ℂ) ^ 2 - k)
  set R : ℝ := ‖(x : ℂ) - r‖
  have h1 :
      (1 / 4 : ℝ) + m / 20 + D ^ 2 / 120 - D / 10 + (1 + x) * m * D / 48 -
          x * D / 30 - 7 * D / 1200 - (3 / 40 : ℝ) * (1 + x) ^ 2 ≤
        (1 / 4 : ℝ) + (1 / 30 : ℝ) * divU_sub - (1 / 900 : ℝ) * normU_sq - (3 / 40 : ℝ) * R ^ 2 := by
    have hXL_D : -x * D ≤ D * XL := by nlinarith
    have hsplit :
        (1 / 4 : ℝ) + (1 / 30 : ℝ) * divU_sub - (1 / 900 : ℝ) * normU_sq - (3 / 40 : ℝ) * R ^ 2 =
          (1 / 4 : ℝ) + m / 20 + D ^ 2 / 120 +
            (-‖Z‖ ^ 2 / 120 + (3 / 40 : ℝ) * ((1 + x) ^ 2 - R ^ 2)) +
            (D * XL) / 30 - normU_sq / 900 - (3 / 40 : ℝ) * (1 + x) ^ 2 := by
      rw [hdivU, hdivW]
      dsimp only [m, D, Z, R]
      ring
    rw [hsplit]
    linarith [hcomb, hXL_D, hU]
  have h1x_pos : 0 < 1200 * (1 + x) := by linarith
  have hfactor :
      1200 * (1 + x) *
        ((1 / 4 : ℝ) + m / 20 + D ^ 2 / 120 - D / 10 + (1 + x) * m * D / 48 -
          x * D / 30 - 7 * D / 1200 - (3 / 40 : ℝ) * (1 + x) ^ 2) =
        D * (93 - 127 * x - 25 * x ^ 2 + 40 * x ^ 3 + 25 * x ^ 4) := by
    dsimp only [m, D]; ring
  have hq : 0 < 93 - 127 * x - 25 * x ^ 2 + 40 * x ^ 3 + 25 * x ^ 4 :=
    quartic_pos_on_unit hx hx1
  have hnonneg : 0 ≤ D * (93 - 127 * x - 25 * x ^ 2 + 40 * x ^ 3 + 25 * x ^ 4) := by
    nlinarith
  have hbase :
      0 ≤ (1 / 4 : ℝ) + m / 20 + D ^ 2 / 120 - D / 10 + (1 + x) * m * D / 48 -
        x * D / 30 - 7 * D / 1200 - (3 / 40 : ℝ) * (1 + x) ^ 2 := by
    nlinarith [hfactor, h1x_pos, hnonneg]
  linarith

end PlanarHardy.Proofs
