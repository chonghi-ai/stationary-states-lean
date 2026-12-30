import StationaryStates.Common.WeightedHamiltonian
import StationaryStates.Common.StepOperator
import StationaryStates.Common.UcpClockModel
import StationaryStates.Common.WeightedClock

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
    (h0 : Φ ∅ = 0) (hF : ∀ x a, (F x a).IsHermitian)
    (x : Fin d → ℤ) (D : Finset (Fin d → ℤ)) (hx : x ∈ D)

include hβ hq hθ h0 hF hx in
theorem clockRegion_power {S : ℝ} (hS : SiteStrength Φ S) (j : ℕ) (A : LocalObs D q) :
    ‖((clockSystem q β κ hκ Φ hΦ F θ) D D x ^ j) A‖ ≤
      Real.exp ((3 * Real.log (q : ℝ) + β*S) * (D.card : ℝ)) * ‖A‖ := by
  let h := Finset.Subset.refl D
  let Y := boxHamiltonian D q Φ
  let hY := boxHamiltonian_hermitian D q Φ hΦ
  let Z := fun a => regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F x a)
  let Z' := fun a => regionEmbed h q (Z a)
  have hZ (a : α) : (Z' a).IsHermitian := regionEmbed_hermitian h q _ <|
    regionEmbed_hermitian (Finset.singleton_subset_iff.mpr hx) q _ (hF x a)
  rw [clockSystem_valid q β κ hκ Φ hΦ F θ h hx]
  have hb := clockPower_bound β κ hκ (regionEmbed h q Y) (regionEmbed_hermitian h q Y hY)
    Z' θ hZ hθ hβ.le j A
  rw [regionEmbed_norm h hq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (boxKMS_volume Φ D hq h0 hS hβ.le) (norm_nonneg A))

include hq hf hθ hx in
theorem stepRegion_power (j : ℕ) (A : LocalObs D q) :
    (stepOperator (quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) D x) θ ^ j) (regionToAmbient (quasiInclusion d q) D A) =
      ((2 : ℂ)⁻¹)^j • regionToAmbient (quasiInclusion d q) D (((clockSystem q β κ hκ Φ hΦ F θ) D D x ^ j) A) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, stepOperator,
      ← translated_clock_finite β κ hκ Φ hΦ F hq hf θ hθ D x hx, ContinuousLinearMap.smul_apply,
      quasiSite_region (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) (clockSystem q β κ hκ Φ hΦ F θ) (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2 (clockSystem_bound_two q β κ hκ Φ hΦ F θ hθ) hx (Finset.Subset.refl D), smul_smul, ← pow_succ,
      pow_succ' ((clockSystem q β κ hκ Φ hΦ F θ) D D x), Module.End.mul_apply]

include hβ hq hf hθ h0 hF hx in
theorem stepRegion_bound {S : ℝ} (hS : SiteStrength Φ S) (j : ℕ) (A : LocalObs D q) :
    ‖(stepOperator (quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) D x) θ ^ j) (regionToAmbient (quasiInclusion d q) D A)‖ ≤
      ((1/2 : ℝ)^j * Real.exp ((3 * Real.log (q : ℝ) + β*S) * (D.card : ℝ))) * ‖A‖ := by
  rw [stepRegion_power β κ hκ Φ hΦ F hq hf θ hθ x D hx, norm_smul, norm_pow, norm_inv,
    Complex.norm_ofNat, regionToAmbient_norm (quasiInclusion d q) quasiInclusion_norm hq, one_div, mul_assoc]
  exact mul_le_mul_of_nonneg_left (clockRegion_power β κ hβ hκ Φ hΦ F hq θ hθ h0 hF x D hx hS j A)
    (by positivity)

end StationaryStates.Common
