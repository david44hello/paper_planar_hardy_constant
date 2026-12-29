-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import PlanarHardy.External.RiemannMapping

@[expose] public section

/-!
# Bridge from Mathlib's `IsSimplyConnected` to the Planar Riemann Mapping Theorem

Combines `Mathlib.Analysis.Complex.BranchLogRoot.exists_continuousOn_pow_eq` with
`DualSmale.Proofs.riemann_mapping_of_hasSqrt` to produce a biholomorphism between any
open simply connected proper domain `Ω ⊂neq ℂ` and the open unit disc `Metric.ball 0 1`,
with nonvanishing derivatives in both directions.
-/

namespace PlanarHardy.Proofs

open Complex Filter Metric Set Topology
open scoped Topology

/-- Every nonvanishing holomorphic function on an open simply connected domain `U ⊆ ℂ`
admits a holomorphic square root on `U`. -/
theorem exists_holomorphic_sqrt {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hg0 : ∀ z ∈ U, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ ∀ z ∈ U, h z ^ 2 = g z := by
  have h0_notMem : (0 : ℂ) ∉ g '' U := by
    rintro ⟨z, hz, hgz⟩
    exact hg0 z hz hgz
  obtain ⟨h, hh_cont, hh_sq⟩ :=
    Complex.exists_continuousOn_pow_eq hUc hUo hg.continuousOn h0_notMem two_ne_zero
  refine ⟨h, ?_, fun z _ => hh_sq z⟩
  intro z hz
  have hhz : h z ≠ 0 := by
    intro h0
    have := hh_sq z
    rw [h0, zero_pow two_ne_zero] at this
    exact hg0 z hz this.symm
  have hsq_deriv : HasStrictDerivAt (fun w : ℂ => w ^ 2) (2 * h z) (h z) := by
    simpa using hasStrictDerivAt_pow (2 : ℕ) (h z)
  have h2hz : (2 : ℂ) * h z ≠ 0 := mul_ne_zero two_ne_zero hhz
  let invSq := hsq_deriv.localInverse (fun w : ℂ => w ^ 2) (2 * h z) (h z) h2hz
  have hinv_deriv : HasStrictDerivAt invSq (2 * h z)⁻¹ (h z ^ 2) :=
    hsq_deriv.to_localInverse h2hz
  have hinv_left : ∀ᶠ y in 𝓝 (h z), invSq (y ^ 2) = y :=
    hsq_deriv.eventually_left_inverse h2hz
  have h_tendsto : Tendsto h (𝓝 z) (𝓝 (h z)) :=
    (hh_cont.continuousAt (hUo.mem_nhds hz)).tendsto
  have h_eq : ∀ᶠ w in 𝓝 z, invSq (g w) = h w := by
    filter_upwards [h_tendsto.eventually hinv_left] with w hw
    simpa [hh_sq w] using hw
  have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (hUo.mem_nhds hz)
  have hcomp : DifferentiableAt ℂ (invSq ∘ g) z := by
    have hinv_at : DifferentiableAt ℂ invSq (g z) := by
      rw [← hh_sq z]
      exact hinv_deriv.hasDerivAt.differentiableAt
    exact hinv_at.comp z hg_at
  have hh_at : DifferentiableAt ℂ h z :=
    hcomp.congr_of_eventuallyEq (h_eq.mono fun w hw => hw.symm)
  exact hh_at.differentiableWithinAt

/-- Every open simply connected subset `U ⊆ ℂ` is analytically simply connected. -/
theorem isAnalyticallySimplyConnected_of_isSimplyConnected {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsSimplyConnected U) :
    DualSmale.Proofs.IsAnalyticallySimplyConnected U :=
  ⟨hUo, hUc.isPathConnected.isConnected, fun _ hg hg0 =>
    exists_holomorphic_sqrt hUo hUc hg hg0⟩

/-- **Planar Riemann Mapping Theorem** for an open simply connected proper domain `Ω ⊂neq ℂ`,
centered at a prescribed basepoint `z₀ ∈ Ω`. -/
theorem riemann_mapping_at {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω)
    (hΩ_proper : Ω ≠ Set.univ) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ (φ ψ : ℂ → ℂ),
      DifferentiableOn ℂ φ Ω ∧ DifferentiableOn ℂ ψ (ball 0 1) ∧
      BijOn φ Ω (ball 0 1) ∧ BijOn ψ (ball 0 1) Ω ∧
      (∀ z ∈ Ω, ψ (φ z) = z) ∧ (∀ w ∈ ball 0 1, φ (ψ w) = w) ∧
      φ z₀ = 0 ∧ ψ 0 = z₀ ∧
      (∀ z ∈ Ω, deriv φ z ≠ 0) ∧ (∀ w ∈ ball 0 1, deriv ψ w ≠ 0) := by
  have hsc := isAnalyticallySimplyConnected_of_isSimplyConnected hΩo hΩc
  obtain ⟨φ, ψ, hφd, hψd, hφb, hψb, hψφ, hφψ, hφ0, _, _⟩ :=
    DualSmale.Proofs.riemann_mapping_of_hasSqrt hsc hΩ_proper hz₀
  have hψ0 : ψ 0 = z₀ := by
    rw [← hφ0]
    exact hψφ z₀ hz₀
  have hφ_dnz : ∀ z ∈ Ω, deriv φ z ≠ 0 :=
    DualSmale.Proofs.deriv_ne_zero_of_injOn hΩo hφd hφb.injOn
  have hψ_dnz : ∀ w ∈ ball (0 : ℂ) 1, deriv ψ w ≠ 0 :=
    DualSmale.Proofs.deriv_ne_zero_of_injOn isOpen_ball hψd hψb.injOn
  exact ⟨φ, ψ, hφd, hψd, hφb, hψb, hψφ, hφψ, hφ0, hψ0, hφ_dnz, hψ_dnz⟩

/-- Existence of a biholomorphism `Φ : 𝔻 → Ω` onto any open simply connected proper domain. -/
theorem exists_riemann_map {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω)
    (hΩ_proper : Ω ≠ Set.univ) :
    ∃ (φ ψ : ℂ → ℂ),
      DifferentiableOn ℂ φ Ω ∧ DifferentiableOn ℂ ψ (ball 0 1) ∧
      BijOn φ Ω (ball 0 1) ∧ BijOn ψ (ball 0 1) Ω ∧
      (∀ z ∈ Ω, ψ (φ z) = z) ∧ (∀ w ∈ ball 0 1, φ (ψ w) = w) ∧
      (∀ z ∈ Ω, deriv φ z ≠ 0) ∧ (∀ w ∈ ball 0 1, deriv ψ w ≠ 0) := by
  obtain ⟨z₀, hz₀⟩ := hΩc.nonempty
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6, _, _, h9, h10⟩ :=
    riemann_mapping_at hΩo hΩc hΩ_proper hz₀
  exact ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h9, h10⟩

end PlanarHardy.Proofs
