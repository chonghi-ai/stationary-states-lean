import StationaryStates.Common.UcpKmsLimit
import StationaryStates.Common.KmsJumpPair

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)
    (hF : ∀ x a, (F x a).IsHermitian)
    (x : Fin d → ℤ) {ω : QuasiLocal d q →L[ℂ] ℂ}

include hΦ hκ hF in
theorem finite_drift_pair {D : Finset (Fin d → ℤ)} (hx : x ∈ D) :
    GaussianPair β (thermalFinite (quasiInclusion d q) Φ D)
      (flowShiftK β κ (thermalFinite (quasiInclusion d q) Φ D) (ambientSpin F x))
      (flowK β κ (thermalFinite (quasiInclusion d q) Φ D) (ambientSpin F x)) := by
  have h := Finset.Subset.refl D
  rw [← ambientSpin_from_box F x hx, ← thermalShiftK_outer (quasiInclusion d q) quasiInclusion_comp Φ hΦ β κ hκ h,
    ← thermalK_outer (quasiInclusion d q) quasiInclusion_comp Φ hΦ β κ hκ h]
  simp only [outerHam,regionEmbed_self]
  have hg (a : α) : (outerSpin F hx a).IsHermitian :=
    regionEmbed_hermitian (Finset.singleton_subset_iff.mpr hx) q _ (hF x a)
  exact finite_gaussian_pair Φ hΦ D _ _ (boxK_gibbs_shift β κ hκ _ _ _ hg)

include hΦ hκ hq hR hr htr hF in
theorem infinite_drift_pair :
    GaussianPair β (thermalLimit (quasiInclusion d q) Φ)
      (flowShiftK β κ (thermalLimit (quasiInclusion d q) Φ) (ambientSpin F x))
      (flowK β κ (thermalLimit (quasiInclusion d q) Φ) (ambientSpin F x)) := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  refine gaussianPair_limit Φ hΦ hq R hr hR htr
    (thermalShiftK_limit (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht β κ hκ (ambientSpin F x))
    (thermal_K_limit (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht β κ hκ (ambientSpin F x)) ?_
  filter_upwards [eventually_ge_atTop ({x} : Finset (Fin d → ℤ))] with D hD
  exact finite_drift_pair β κ hκ Φ hΦ F hF x (Finset.singleton_subset_iff.mp hD)

end StationaryStates.Common
