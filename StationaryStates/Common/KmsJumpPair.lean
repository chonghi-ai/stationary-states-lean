import StationaryStates.Common.UcpKmsJump
import StationaryStates.Common.InfiniteFormula
import StationaryStates.Common.KmsTransport

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {α : Type}
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)
    (hF : ∀ x a, (F x a).IsHermitian)
    (x : Fin d → ℤ) {ω : QuasiLocal d q →L[ℂ] ℂ}

theorem ambientSpin_from_box {D : Finset (Fin d → ℤ)} (hx : x ∈ D) :
    (fun a => regionToAmbient (quasiInclusion d q) D (outerSpin F hx a)) = ambientSpin F x := by
  funext a
  exact regionToAmbient_comp _ quasiInclusion_comp (Finset.singleton_subset_iff.mpr hx) _

include hΦ hκ in
theorem finite_jump_pair {D : Finset (Fin d → ℤ)} (hx : x ∈ D) (a : α) (s : ℝ) :
    GaussianPair β (thermalFinite (quasiInclusion d q) Φ D)
      (flowJump (-3*β) κ (thermalFinite (quasiInclusion d q) Φ D) (ambientSpin F x a) s)
      (flowJump β κ (thermalFinite (quasiInclusion d q) Φ D) (ambientSpin F x a) s) := by
  have h := Finset.Subset.refl D
  rw [← ambientSpin_from_box F x hx]
  dsimp only
  rw [← thermalJump_outer (quasiInclusion d q) quasiInclusion_comp Φ hΦ (-3*β) κ hκ h,
      ← thermalJump_outer (quasiInclusion d q) quasiInclusion_comp Φ hΦ β κ hκ h]
  simp only [outerHam,regionEmbed_self]
  exact finite_gaussian_pair Φ hΦ D _ _ (boxJump_gibbs_shift β κ hκ _ _ _ s)

include hΦ hκ hq hR hr htr in
theorem infinite_jump_pair (a : α) (s : ℝ) :
    GaussianPair β (thermalLimit (quasiInclusion d q) Φ)
      (flowJump (-3*β) κ (thermalLimit (quasiInclusion d q) Φ) (ambientSpin F x a) s)
      (flowJump β κ (thermalLimit (quasiInclusion d q) Φ) (ambientSpin F x a) s) := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  refine gaussianPair_limit Φ hΦ hq R hr hR htr
    (thermal_jump_limit (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht (-3*β) κ hκ (ambientSpin F x a) s)
    (thermal_jump_limit (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht β κ hκ (ambientSpin F x a) s) ?_
  filter_upwards [eventually_ge_atTop ({x} : Finset (Fin d → ℤ))] with D hD
  exact finite_jump_pair β κ hκ Φ hΦ F x (Finset.singleton_subset_iff.mp hD) a s

end StationaryStates.Common
