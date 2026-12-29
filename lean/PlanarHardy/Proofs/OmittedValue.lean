-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.TaylorSeries
public import PlanarHardy.External.AreaTheorem
public import PlanarHardy.Proofs.RiemannBridge
public import PlanarHardy.Proofs.Witnesses

@[expose] public section

/-!
# Section 3: Exterior Area Bound (3.1) and Omitted-Value Möbius Transform

Proves:
1. For any normalized univalent map `g : 𝔻 → ℂ` (`g 0 = 0`, `g' 0 = 1`), its reciprocal
   `h(z) = z / g(z) = 1 - 2 x z + k z² + v z³ + ⋯` is holomorphic and nonvanishing on `𝔻`,
   admits a holomorphic square root `q` with `q 0 = 1`, and the odd exterior univalent map
   `F(ζ) = ζ q(ζ⁻²)` satisfies Gronwall's area inequality, giving Equation (3.1):
   `3 ‖k - x²‖² + 5 ‖v + x (k - x²)‖² ≤ 4 (1 - ‖x‖²)`.
2. For any omitted value `w ∉ g '' 𝔻` (`w ≠ 0`), `g_w(z) = g(z) / (1 - g(z)/w)` is again
   normalized univalent with `z / g_w(z) = z / g(z) - z / w`, preserving `k, v` and shifting
   `x ↦ r = x + 1 / (2 w)` with `‖x - r‖ = 1 / (2 ‖w‖)`.
3. Coefficient bridge relating `g''(0), g'''(0)` to `x, b, k, B = 3 b - 8 x²`, and `Z = B - x² = 3(x² - k)`.
-/

namespace PlanarHardy.Proofs

open Complex Filter Metric Set Topology
open scoped Topology

/-- Reciprocal function `h(z) = z / g(z)` (with removable value `1` at `0`) for a normalized
univalent map `g : 𝔻 → ℂ`. Defined via `(dslope g 0 z)⁻¹` so holomorphicity on `𝔻` is immediate. -/
noncomputable def recipMap (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (dslope g 0 z)⁻¹

lemma recipMap_zero {g : ℂ → ℂ} (hdg0 : deriv g 0 = 1) : recipMap g 0 = 1 := by
  simp [recipMap, dslope_same, hdg0]

lemma recipMap_of_ne_zero {g : ℂ → ℂ} (hg0 : g 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    recipMap g z = z / g z := by
  simp [recipMap, dslope_of_ne _ hz, slope_def_field, hg0, inv_div]

lemma dslope_ne_zero_of_univalent {g : ℂ → ℂ} (hg_inj : InjOn g (ball 0 1))
    (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dslope g 0 z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [dslope_same, hdg0]
  · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hg0, sub_zero]
    refine div_ne_zero ?_ hz0
    intro hgz
    have := hg_inj hz (mem_ball_self zero_lt_one) (hgz.trans hg0.symm)
    exact hz0 this

lemma differentiableOn_recipMap {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball 0 1))
    (hg_inj : InjOn g (ball 0 1)) (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 1) :
    DifferentiableOn ℂ (recipMap g) (ball 0 1) := by
  have hd_diff : DifferentiableOn ℂ (dslope g 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hg_diff
  exact hd_diff.inv fun z hz => dslope_ne_zero_of_univalent hg_inj hg0 hdg0 hz

lemma recipMap_ne_zero {g : ℂ → ℂ} (hg_inj : InjOn g (ball 0 1))
    (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    recipMap g z ≠ 0 :=
  inv_ne_zero (dslope_ne_zero_of_univalent hg_inj hg0 hdg0 hz)

lemma mul_recipMap {g : ℂ → ℂ} (hg_inj : InjOn g (ball 0 1))
    (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    g z * recipMap g z = z := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hg0]
  · rw [recipMap_of_ne_zero hg0 hz0]
    have hgz : g z ≠ 0 := fun h0 =>
      hz0 (hg_inj hz (mem_ball_self zero_lt_one) (h0.trans hg0.symm))
    exact mul_div_cancel₀ z hgz

/-- First three Taylor coefficients of a holomorphic square root `q` of `h` at `0`
(`q 0 = 1`, `q z ^ 2 = h z` on `ball 0 1`). -/
lemma sqrt_taylor_coeffs {h q : ℂ → ℂ} (hq_diff : DifferentiableOn ℂ q (ball 0 1))
    (hq0 : q 0 = 1) (hsq : ∀ z ∈ ball (0 : ℂ) 1, q z ^ 2 = h z) :
    let x : ℂ := -(deriv h 0) / 2
    let k : ℂ := iteratedDeriv 2 h 0 / 2
    let v : ℂ := iteratedDeriv 3 h 0 / 6
    deriv q 0 = -x ∧
    iteratedDeriv 2 q 0 / 2 = (k - x ^ 2) / 2 ∧
    iteratedDeriv 3 q 0 / 6 = (v + x * (k - x ^ 2)) / 2 := by
  intro x k v
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have hq_an : AnalyticOnNhd ℂ q (ball 0 1) := hq_diff.analyticOnNhd isOpen_ball
  have hq1_diff : DifferentiableOn ℂ (deriv q) (ball 0 1) :=
    (hq_an.deriv).differentiableOn
  have hq2_diff : DifferentiableOn ℂ (iteratedDeriv 2 q) (ball 0 1) := by
    have : iteratedDeriv 2 q = deriv (deriv q) := by
      ext z; simp [iteratedDeriv_succ]
    rw [this]
    exact (hq1_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
  -- First derivative of `q^2 = h` on `ball 0 1`
  have hd1_on : ∀ z ∈ ball (0 : ℂ) 1, deriv h z = 2 * q z * deriv q z := by
    intro z hz
    have hev : (fun w => q w ^ 2) =ᶠ[𝓝 z] h :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hsq
    have hdq : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdp : HasDerivAt (fun w => q w ^ 2) (2 * q z * deriv q z) z := by
      have hpow : HasDerivAt (fun w => q w ^ 2) ((2 : ℕ) * q z ^ (2 - 1) * deriv q z) z :=
        (hasDerivAt_pow 2 (q z)).comp z hdq
      convert hpow using 1; simp
    rw [← hev.deriv_eq, hdp.deriv]
  -- Second derivative of `h` on `ball 0 1`
  have hd2_on : ∀ z ∈ ball (0 : ℂ) 1,
      iteratedDeriv 2 h z = 2 * (deriv q z) ^ 2 + 2 * q z * iteratedDeriv 2 q z := by
    intro z hz
    have hev : (fun w => 2 * q w * deriv q w) =ᶠ[𝓝 z] deriv h :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => (hd1_on w hw).symm
    have hdq : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdq1 : HasDerivAt (deriv q) (iteratedDeriv 2 q z) z := by
      have h := (hq1_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      simpa [iteratedDeriv_succ] using h
    have hdp : HasDerivAt (fun w => 2 * q w * deriv q w)
        (2 * (deriv q z) ^ 2 + 2 * q z * iteratedDeriv 2 q z) z := by
      have := (hdq.const_mul (2 : ℂ)).mul hdq1
      convert this using 1; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← hev.deriv_eq, hdp.deriv]
  -- Third derivative of `h` at `0`
  have hd3_0 : iteratedDeriv 3 h 0 =
      6 * deriv q 0 * iteratedDeriv 2 q 0 + 2 * q 0 * iteratedDeriv 3 q 0 := by
    have hev : (fun w => 2 * (deriv q w) ^ 2 + 2 * q w * iteratedDeriv 2 q w) =ᶠ[𝓝 (0 : ℂ)]
        iteratedDeriv 2 h :=
      Filter.eventually_of_mem hmem fun w hw => (hd2_on w hw).symm
    have hdq : HasDerivAt q (deriv q 0) 0 := (hq_diff.differentiableAt hmem).hasDerivAt
    have hdq1 : HasDerivAt (deriv q) (iteratedDeriv 2 q 0) 0 := by
      simpa [iteratedDeriv_succ] using (hq1_diff.differentiableAt hmem).hasDerivAt
    have hdq2 : HasDerivAt (iteratedDeriv 2 q) (iteratedDeriv 3 q 0) 0 := by
      simpa [iteratedDeriv_succ] using (hq2_diff.differentiableAt hmem).hasDerivAt
    have hdp : HasDerivAt (fun w => 2 * (deriv q w) ^ 2 + 2 * q w * iteratedDeriv 2 q w)
        (6 * deriv q 0 * iteratedDeriv 2 q 0 + 2 * q 0 * iteratedDeriv 3 q 0) 0 := by
      have ha : HasDerivAt (fun w => 2 * (deriv q w) ^ 2)
          (2 * ((2 : ℕ) * deriv q 0 ^ (2 - 1) * iteratedDeriv 2 q 0)) 0 :=
        ((hasDerivAt_pow 2 (deriv q 0)).comp (0 : ℂ) hdq1).const_mul (2 : ℂ)
      have hb := (hdq.const_mul (2 : ℂ)).fun_mul hdq2
      convert ha.fun_add hb using 1; simp; ring
    rw [iteratedDeriv_succ, ← hev.deriv_eq, hdp.deriv]
  have h1 := hd1_on 0 (mem_ball_self zero_lt_one)
  have h2 := hd2_on 0 (mem_ball_self zero_lt_one)
  rw [hq0] at h1 h2 hd3_0
  have hc1 : deriv q 0 = -x := by dsimp only [x]; linear_combination -h1 / 2
  have hc2 : iteratedDeriv 2 q 0 / 2 = (k - x ^ 2) / 2 := by
    rw [hc1] at h2
    dsimp only [k]
    linear_combination -h2 / 4
  have hc3 : iteratedDeriv 3 q 0 / 6 = (v + x * (k - x ^ 2)) / 2 := by
    have hq2_eq : iteratedDeriv 2 q 0 = k - x ^ 2 := by linear_combination 2 * hc2
    rw [hc1, hq2_eq] at hd3_0
    dsimp only [v]
    linear_combination -hd3_0 / 12
  exact ⟨hc1, hc2, hc3⟩

/-- **Equation (3.1) of the paper (for complex `x`).**
For any normalized univalent map `g : 𝔻 → ℂ` (`g 0 = 0`, `deriv g 0 = 1`), with
`h = recipMap g`, `x = -(deriv h 0)/2`, `k = iteratedDeriv 2 h 0 / 2`, `v = iteratedDeriv 3 h 0 / 6`,
we have `3 ‖k - x²‖² + 5 ‖v + x (k - x²)‖² ≤ 4 (1 - ‖x‖²)`. -/
theorem area_bound_3_1 {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball 0 1))
    (hg_inj : InjOn g (ball 0 1)) (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 1) :
    let h := recipMap g
    let x : ℂ := -(deriv h 0) / 2
    let k : ℂ := iteratedDeriv 2 h 0 / 2
    let v : ℂ := iteratedDeriv 3 h 0 / 6
    3 * ‖k - x ^ 2‖ ^ 2 + 5 * ‖v + x * (k - x ^ 2)‖ ^ 2 ≤ 4 * (1 - ‖x‖ ^ 2) := by
  intro h x k v
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    differentiableOn_recipMap hg_diff hg_inj hg0 hdg0
  have hh_nz : ∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0 :=
    fun z hz => recipMap_ne_zero hg_inj hg0 hdg0 hz
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := isSimplyConnected_unitBall
  obtain ⟨q₀, hq₀_diff, hq₀_sq⟩ := exists_holomorphic_sqrt isOpen_ball hsc hh_diff hh_nz
  have hq₀0 : q₀ 0 ^ 2 = 1 := by
    rw [hq₀_sq 0 (mem_ball_self zero_lt_one)]
    exact recipMap_zero hdg0
  let q : ℂ → ℂ := fun z => if q₀ 0 = 1 then q₀ z else -q₀ z
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) := by
    by_cases h1 : q₀ 0 = 1
    · simpa [q, h1] using hq₀_diff
    · simpa [q, h1] using hq₀_diff.neg
  have hq0 : q 0 = 1 := by
    by_cases h1 : q₀ 0 = 1
    · simp [q, h1]
    · have hneg : q₀ 0 = -1 := by
        rcases sq_eq_one_iff.mp hq₀0 with hp | hm
        · exact (h1 hp).elim
        · exact hm
      simp [q, h1, hneg]
  have hq_sq : ∀ z ∈ ball (0 : ℂ) 1, q z ^ 2 = h z := by
    intro z hz
    by_cases h1 : q₀ 0 = 1
    · simp [q, h1, hq₀_sq z hz]
    · simp [q, h1, hq₀_sq z hz]
  -- Exterior odd univalent map `F(ζ) = ζ * q(ζ⁻²)` on `{ζ | 1 < ‖ζ‖}`
  let F : ℂ → ℂ := fun ζ => ζ * q (ζ ^ 2)⁻¹
  have h_inv_mem : ∀ ζ : ℂ, 1 < ‖ζ‖ → (ζ ^ 2)⁻¹ ∈ ball (0 : ℂ) 1 := by
    intro ζ hζ
    rw [mem_ball_zero_iff, norm_inv, norm_pow]
    have h1 : 1 < ‖ζ‖ ^ 2 := by nlinarith
    exact inv_lt_one_of_one_lt₀ h1
  have hF_diff : DifferentiableOn ℂ F {ζ | 1 < ‖ζ‖} := by
    refine differentiableOn_id.mul ?_
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := by
      intro h0
      have hlt : 1 < ‖ζ‖ := hζ
      rw [h0, norm_zero] at hlt; linarith
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => (w ^ 2)⁻¹) ζ :=
      (differentiableAt_id.pow 2).inv (pow_ne_zero 2 hζ0)
    have hd2 : DifferentiableAt ℂ q (ζ ^ 2)⁻¹ :=
      hq_diff.differentiableAt (isOpen_ball.mem_nhds (h_inv_mem ζ hζ))
    exact (hd2.comp ζ hd1).differentiableWithinAt
  have hF_inj : InjOn F {ζ | 1 < ‖ζ‖} := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ hFeq
    have hζ₁0 : ζ₁ ≠ 0 := fun h0 => by
      have hlt : 1 < ‖ζ₁‖ := hζ₁
      rw [h0, norm_zero] at hlt; linarith
    have hζ₂0 : ζ₂ ≠ 0 := fun h0 => by
      have hlt : 1 < ‖ζ₂‖ := hζ₂
      rw [h0, norm_zero] at hlt; linarith
    have hFsq : ∀ ζ : ℂ, 1 < ‖ζ‖ → F ζ ^ 2 = (g (ζ ^ 2)⁻¹)⁻¹ := by
      intro ζ hζ
      have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hζ; linarith
      have hm := h_inv_mem ζ hζ
      have h1 : F ζ ^ 2 = ζ ^ 2 * h (ζ ^ 2)⁻¹ := by
        dsimp only [F]; rw [mul_pow, hq_sq _ hm]
      rw [h1]
      dsimp only [h]
      rw [recipMap_of_ne_zero hg0 (inv_ne_zero (pow_ne_zero 2 hζ0))]
      field_simp [hζ0]
    have hgsq : (g (ζ₁ ^ 2)⁻¹)⁻¹ = (g (ζ₂ ^ 2)⁻¹)⁻¹ := by
      rw [← hFsq ζ₁ hζ₁, ← hFsq ζ₂ hζ₂, hFeq]
    have hgeq : g (ζ₁ ^ 2)⁻¹ = g (ζ₂ ^ 2)⁻¹ := inv_injective hgsq
    have hsq_inv : (ζ₁ ^ 2)⁻¹ = (ζ₂ ^ 2)⁻¹ := hg_inj (h_inv_mem ζ₁ hζ₁) (h_inv_mem ζ₂ hζ₂) hgeq
    have hsq_eq : ζ₁ ^ 2 = ζ₂ ^ 2 := inv_injective hsq_inv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · exact heq
    · exfalso
      have hFneg : F ζ₁ = -F ζ₂ := by
        dsimp only [F]
        rw [hneg, neg_sq]
        ring
      have hF20 : F ζ₂ = 0 := by linear_combination (hFeq.symm.trans hFneg) / 2
      have hq20 : q (ζ₂ ^ 2)⁻¹ = 0 := by
        rcases mul_eq_zero.mp hF20 with h0 | h0
        · exact (hζ₂0 h0).elim
        · exact h0
      have hh20 : h (ζ₂ ^ 2)⁻¹ = 0 := by
        rw [← hq_sq _ (h_inv_mem ζ₂ hζ₂), hq20, zero_pow two_ne_zero]
      exact hh_nz _ (h_inv_mem ζ₂ hζ₂) hh20
  -- Power series of `q` on `ball 0 1` -> Laurent series of `F(ζ) - ζ`
  let c : ℕ → ℂ := fun m => iteratedDeriv m q 0 / (m.factorial : ℂ)
  have hc0 : c 0 = 1 := by simp [c, hq0]
  have hq_hasSum : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun m : ℕ => c m * w ^ m) (q w) := by
    intro w hw
    have hts := Complex.hasSum_taylorSeries_on_ball hq_diff hw
    refine hts.congr_fun fun m => ?_
    simp only [c, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  -- Laurent coefficients `b (2m+1) = c (m+1)`, `b (2m) = 0`
  let b : ℕ → ℂ := fun n => if n % 2 = 1 then c ((n + 1) / 2) else 0
  have hF_hasSum : ∀ ζ : ℂ, 1 < ‖ζ‖ → HasSum (fun n : ℕ => b n * (ζ ^ n)⁻¹) (F ζ - ζ) := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hζ; linarith
    have h1 := hq_hasSum (ζ ^ 2)⁻¹ (h_inv_mem ζ hζ)
    -- Shift off `m = 0`: `c 0 * 1 = 1`
    have h2 : HasSum (fun m : ℕ => c (m + 1) * ((ζ ^ 2)⁻¹) ^ (m + 1)) (q (ζ ^ 2)⁻¹ - 1) := by
      have hsub := (hasSum_nat_add_iff' 1).mpr h1
      simpa [Finset.sum_range_one, hc0] using hsub
    have h3 : HasSum (fun m : ℕ => ζ * (c (m + 1) * ((ζ ^ 2)⁻¹) ^ (m + 1))) (F ζ - ζ) := by
      have hm := h2.mul_left ζ
      convert hm using 1
      dsimp only [F]; ring
    have hterm : ∀ m : ℕ, ζ * (c (m + 1) * ((ζ ^ 2)⁻¹) ^ (m + 1)) =
        b (2 * m + 1) * (ζ ^ (2 * m + 1))⁻¹ := by
      intro m
      have hb : b (2 * m + 1) = c (m + 1) := by
        dsimp only [b]
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        rw [if_pos hmod, hdiv]
      rw [hb]
      have hpow : ((ζ ^ 2)⁻¹) ^ (m + 1) = (ζ ^ (2 * m + 2))⁻¹ := by
        rw [inv_pow, ← pow_mul]
        rfl
      rw [hpow, pow_succ]
      field_simp [hζ0]
    have h4 : HasSum (fun m : ℕ => b (2 * m + 1) * (ζ ^ (2 * m + 1))⁻¹) (F ζ - ζ) :=
      h3.congr_fun fun m => (hterm m).symm
    -- Embed odd indices `m ↦ 2 * m + 1` into `ℕ`
    have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := by
      intro m₁ m₂ heq; dsimp only at heq; omega
    have hzero_even : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => 2 * m + 1) →
        b n * (ζ ^ n)⁻¹ = 0 := by
      intro n hn
      have hmod : n % 2 ≠ 1 := by
        intro hodd
        apply hn
        exact ⟨n / 2, by dsimp only; omega⟩
      simp [b, hmod]
    exact (Function.Injective.hasSum_iff hinj hzero_even).mp h4
  have ⟨hsumm, htsum⟩ := Goodman.PlaneDegree.area_theorem F b hF_diff hF_inj hF_hasSum
  have hfin : ∑ n ∈ ({1, 3, 5} : Finset ℕ), (n : ℝ) * ‖b n‖ ^ 2 ≤ 1 :=
    (hsumm.sum_le_tsum {1, 3, 5} (fun n _ => by positivity)).trans htsum
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton] at hfin
  have hb1 : b 1 = c 1 := by simp [b]
  have hb3 : b 3 = c 2 := by simp [b]
  have hb5 : b 5 = c 3 := by simp [b]
  rw [hb1, hb3, hb5] at hfin
  have ⟨hc1, hc2, hc3⟩ := sqrt_taylor_coeffs hq_diff hq0 hq_sq
  have hc1_eq : c 1 = -x := by simpa [c] using hc1
  have hc2_eq : c 2 = (k - x ^ 2) / 2 := by
    simpa [c, Nat.factorial] using hc2
  have hc3_eq : c 3 = (v + x * (k - x ^ 2)) / 2 := by
    simpa [c, Nat.factorial] using hc3
  rw [hc1_eq, hc2_eq, hc3_eq] at hfin
  simp only [norm_neg, norm_div, Complex.norm_ofNat, Nat.cast_one, one_mul,
    Nat.cast_ofNat] at hfin
  nlinarith

/-- Omitted-value Möbius transform `g_w(z) = g(z) / (1 - g(z)/w)` preserves `k, v` and
shifts `x ↦ r = x + 1 / (2 w)`, yielding the second truncated area bound (3.1) with
`‖x - r‖ = 1 / (2 ‖w‖)`. -/
theorem omitted_value_area_bound {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball 0 1))
    (hg_inj : InjOn g (ball 0 1)) (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 1)
    {w : ℂ} (hw_ne : w ≠ 0) (hw_omit : w ∉ g '' ball 0 1) :
    let h := recipMap g
    let x : ℂ := -(deriv h 0) / 2
    let k : ℂ := iteratedDeriv 2 h 0 / 2
    let v : ℂ := iteratedDeriv 3 h 0 / 6
    let r : ℂ := x + 1 / (2 * w)
    3 * ‖k - r ^ 2‖ ^ 2 + 5 * ‖v + r * (k - r ^ 2)‖ ^ 2 ≤ 4 * (1 - ‖r‖ ^ 2) ∧
      ‖x - r‖ = 1 / (2 * ‖w‖) := by
  intro h x k v r
  let gw : ℂ → ℂ := fun z => g z / (1 - g z / w)
  have hdenom_nz : ∀ z ∈ ball (0 : ℂ) 1, 1 - g z / w ≠ 0 := by
    intro z hz h0
    have : g z = w := by
      have h1 : g z / w = 1 := (sub_eq_zero.mp h0).symm
      exact (div_eq_one_iff_eq hw_ne).mp h1
    exact hw_omit ⟨z, hz, this⟩
  have hgw_diff : DifferentiableOn ℂ gw (ball 0 1) :=
    hg_diff.div ((differentiableOn_const 1).sub (hg_diff.div_const w)) hdenom_nz
  have hgw_inj : InjOn gw (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hd1 := hdenom_nz z₁ hz₁
    have hd2 := hdenom_nz z₂ hz₂
    have hmul : g z₁ * (1 - g z₂ / w) = g z₂ * (1 - g z₁ / w) := by
      dsimp only [gw] at heq
      exact (div_eq_div_iff hd1 hd2).mp heq
    have hge : g z₁ = g z₂ := by linear_combination hmul
    exact hg_inj hz₁ hz₂ hge
  have hgw0 : gw 0 = 0 := by simp [gw, hg0]
  have hdgw0 : deriv gw 0 = 1 := by
    have hmem : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
    have hdg : HasDerivAt g 1 0 := hdg0 ▸ (hg_diff.differentiableAt hmem).hasDerivAt
    have hd_den : HasDerivAt (fun z => 1 - g z / w) (-(1 / w)) 0 := by
      have := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub (hdg.div_const w)
      simpa using this
    have hd_q := hdg.fun_div hd_den (by simp [hg0])
    simpa [gw, hg0] using hd_q.deriv
  have hrecip_eq : ∀ z ∈ ball (0 : ℂ) 1, recipMap gw z = h z - z / w := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [recipMap_zero hdgw0, h, recipMap_zero hdg0]
    · dsimp only [h]
      rw [recipMap_of_ne_zero hgw0 hz0, recipMap_of_ne_zero hg0 hz0]
      have hgz : g z ≠ 0 := fun h0 =>
        hz0 (hg_inj hz (mem_ball_self zero_lt_one) (h0.trans hg0.symm))
      have hd := hdenom_nz z hz
      dsimp only [gw]
      field_simp [hgz, hd, hw_ne]
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have hev : recipMap gw =ᶠ[𝓝 (0 : ℂ)] (fun z => h z - z / w) :=
    Filter.eventually_of_mem hmem hrecip_eq
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    differentiableOn_recipMap hg_diff hg_inj hg0 hdg0
  have hd1_w : deriv (recipMap gw) 0 = deriv h 0 - 1 / w := by
    rw [hev.deriv_eq]
    have h1 := (hh_diff.differentiableAt hmem).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z / w) (1 / w) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const w
    exact (h1.sub h2).deriv
  have hd2_w : iteratedDeriv 2 (recipMap gw) 0 = iteratedDeriv 2 h 0 := by
    have hev1 : deriv (recipMap gw) =ᶠ[𝓝 (0 : ℂ)] (fun z => deriv h z - 1 / w) := by
      filter_upwards [hmem] with z hz
      have hevz : recipMap gw =ᶠ[𝓝 z] (fun ζ => h ζ - ζ / w) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hrecip_eq
      rw [hevz.deriv_eq]
      have h1 := (hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h2 : HasDerivAt (fun ζ : ℂ => ζ / w) (1 / w) z := by
        simpa using (hasDerivAt_id z).div_const w
      exact (h1.sub h2).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hev1.deriv_eq]
    have h1 := ((hh_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt hmem).hasDerivAt
    simpa using (h1.sub (hasDerivAt_const (0 : ℂ) (1 / w))).deriv
  have hd3_w : iteratedDeriv 3 (recipMap gw) 0 = iteratedDeriv 3 h 0 := by
    have hev2 : iteratedDeriv 2 (recipMap gw) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 2 h := by
      filter_upwards [hmem] with z hz
      have hev1z : deriv (recipMap gw) =ᶠ[𝓝 z] (fun ζ => deriv h ζ - 1 / w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
        have hevζ : recipMap gw =ᶠ[𝓝 ζ] (fun u => h u - u / w) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) hrecip_eq
        rw [hevζ.deriv_eq]
        have h1 := (hh_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
        have h2 : HasDerivAt (fun u : ℂ => u / w) (1 / w) ζ := by
          simpa using (hasDerivAt_id ζ).div_const w
        exact (h1.sub h2).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hev1z.deriv_eq]
      have h1 := ((hh_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      simpa using (h1.sub (hasDerivAt_const z (1 / w))).deriv
    rw [iteratedDeriv_succ (n := 2), iteratedDeriv_succ (n := 2), hev2.deriv_eq]
  have harea := area_bound_3_1 hgw_diff hgw_inj hgw0 hdgw0
  have hr_eq : -(deriv (recipMap gw) 0) / 2 = r := by
    rw [hd1_w]; dsimp only [r, x]; ring
  have hk_eq : iteratedDeriv 2 (recipMap gw) 0 / 2 = k := by rw [hd2_w]
  have hv_eq : iteratedDeriv 3 (recipMap gw) 0 / 6 = v := by rw [hd3_w]
  constructor
  · simpa only [hr_eq, hk_eq, hv_eq] using harea
  · have hxr : x - r = -(1 / (2 * w)) := by dsimp only [r]; ring
    rw [hxr, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat]

/-- Coefficient relations between `g(z) = z + 2 x z² + b z³ + ⋯` and `h(z) = z / g(z)`:
`x = -(deriv h 0)/2 = iteratedDeriv 2 g 0 / 4`, and
`3 * (iteratedDeriv 3 g 0 / 6) - 8 * x² - x² = 3 * (x² - iteratedDeriv 2 h 0 / 2)`. -/
theorem recip_taylor_relations {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball 0 1))
    (hg_inj : InjOn g (ball 0 1)) (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 1) :
    let h := recipMap g
    let x : ℂ := -(deriv h 0) / 2
    let k : ℂ := iteratedDeriv 2 h 0 / 2
    let b : ℂ := iteratedDeriv 3 g 0 / 6
    iteratedDeriv 2 g 0 = 4 * x ∧
      (3 * b - 8 * x ^ 2) - x ^ 2 = 3 * (x ^ 2 - k) := by
  intro h x k b
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    differentiableOn_recipMap hg_diff hg_inj hg0 hdg0
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) := hg_diff.analyticOnNhd isOpen_ball
  have hh_an : AnalyticOnNhd ℂ h (ball 0 1) := hh_diff.analyticOnNhd isOpen_ball
  have hprod : ∀ z ∈ ball (0 : ℂ) 1, g z * h z = z :=
    fun z hz => mul_recipMap hg_inj hg0 hdg0 hz
  -- Differentiate `g * h = id` once, twice, thrice on `ball 0 1`
  have hd1_on : ∀ z ∈ ball (0 : ℂ) 1, deriv g z * h z + g z * deriv h z = 1 := by
    intro z hz
    have hev : (fun w => g w * h w) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hprod
    have hdg := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdh := (hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have := (hdg.fun_mul hdh).deriv
    rw [hev.deriv_eq, deriv_id] at this
    exact this.symm
  have hd2_on : ∀ z ∈ ball (0 : ℂ) 1,
      iteratedDeriv 2 g z * h z + 2 * deriv g z * deriv h z + g z * iteratedDeriv 2 h z = 0 := by
    intro z hz
    have hev : (fun w => deriv g w * h w + g w * deriv h w) =ᶠ[𝓝 z] fun _ => (1 : ℂ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hd1_on
    have hdg := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdh := (hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g z) z := by
      simpa [iteratedDeriv_succ] using (hg_an.deriv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdh1 : HasDerivAt (deriv h) (iteratedDeriv 2 h z) z := by
      simpa [iteratedDeriv_succ] using (hh_an.deriv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdp : HasDerivAt (fun w => deriv g w * h w + g w * deriv h w)
        (iteratedDeriv 2 g z * h z + 2 * deriv g z * deriv h z + g z * iteratedDeriv 2 h z) z := by
      convert (hdg1.fun_mul hdh).fun_add (hdg.fun_mul hdh1) using 1; ring
    have h0 := hdp.deriv
    rw [hev.deriv_eq, deriv_const] at h0
    exact h0.symm
  have hd3_0 :
      iteratedDeriv 3 g 0 * h 0 + 3 * iteratedDeriv 2 g 0 * deriv h 0 +
        3 * deriv g 0 * iteratedDeriv 2 h 0 + g 0 * iteratedDeriv 3 h 0 = 0 := by
    have hev : (fun w => iteratedDeriv 2 g w * h w + 2 * deriv g w * deriv h w +
        g w * iteratedDeriv 2 h w) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem hmem hd2_on
    have hdg := (hg_diff.differentiableAt hmem).hasDerivAt
    have hdh := (hh_diff.differentiableAt hmem).hasDerivAt
    have hdg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0 := by
      simpa [iteratedDeriv_succ] using (hg_an.deriv.differentiableOn.differentiableAt hmem).hasDerivAt
    have hdh1 : HasDerivAt (deriv h) (iteratedDeriv 2 h 0) 0 := by
      simpa [iteratedDeriv_succ] using (hh_an.deriv.differentiableOn.differentiableAt hmem).hasDerivAt
    have hdg2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g 0) 0 := by
      have h2d : DifferentiableOn ℂ (iteratedDeriv 2 g) (ball 0 1) := by
        have : iteratedDeriv 2 g = deriv (deriv g) := by ext z; simp [iteratedDeriv_succ]
        rw [this]; exact hg_an.deriv.deriv.differentiableOn
      simpa [iteratedDeriv_succ] using (h2d.differentiableAt hmem).hasDerivAt
    have hdh2 : HasDerivAt (iteratedDeriv 2 h) (iteratedDeriv 3 h 0) 0 := by
      have h2d : DifferentiableOn ℂ (iteratedDeriv 2 h) (ball 0 1) := by
        have : iteratedDeriv 2 h = deriv (deriv h) := by ext z; simp [iteratedDeriv_succ]
        rw [this]; exact hh_an.deriv.deriv.differentiableOn
      simpa [iteratedDeriv_succ] using (h2d.differentiableAt hmem).hasDerivAt
    have hdp : HasDerivAt (fun w => iteratedDeriv 2 g w * h w + 2 * deriv g w * deriv h w +
        g w * iteratedDeriv 2 h w)
        (iteratedDeriv 3 g 0 * h 0 + 3 * iteratedDeriv 2 g 0 * deriv h 0 +
          3 * deriv g 0 * iteratedDeriv 2 h 0 + g 0 * iteratedDeriv 3 h 0) 0 := by
      convert ((hdg2.fun_mul hdh).fun_add ((hdg1.const_mul (2 : ℂ)).fun_mul hdh1)).fun_add (hdg.fun_mul hdh2) using 1
      ring
    have h0 := hdp.deriv
    rw [hev.deriv_eq, deriv_const] at h0
    exact h0.symm
  have h2 := hd2_on 0 (mem_ball_self zero_lt_one)
  have hh0 : h 0 = 1 := recipMap_zero hdg0
  rw [hg0, hdg0, hh0] at h2 hd3_0
  have hg2 : iteratedDeriv 2 g 0 = 4 * x := by
    dsimp only [x]; linear_combination h2
  refine ⟨hg2, ?_⟩
  rw [hg2] at hd3_0
  have hdh0 : deriv h 0 = -2 * x := by dsimp only [x]; ring
  rw [hdh0] at hd3_0
  dsimp only [b, k]
  linear_combination hd3_0 / 2

end PlanarHardy.Proofs
