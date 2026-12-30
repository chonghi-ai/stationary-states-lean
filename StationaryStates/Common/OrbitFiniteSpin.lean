import StationaryStates.Common.OrbitRateTest
import StationaryStates.Common.OrbitTestSpin
import StationaryStates.Common.ThermalEmbedding

/-! The finite-origin thermal filters can be translated before or after
passing to the working volume. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {α : Type}
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    (θ : ℝ) (hθ : 0 ≤ θ)

def finiteDefectSpin (a : α) (r : ℝ) (D : Finset (Fin d → ℤ)) : QuasiLocal d q :=
  flowFilter (thermalFinite (quasiInclusion d q) Φ D) (defectKernel β κ r) (ambientSpin F 0 a)

include hκ hΦ hq htr

include hR hr in
theorem finiteDefectSpin_tendsto (a : α) (r : ℝ) :
    Tendsto (finiteDefectSpin β κ Φ F a r) atTop (𝓝 (defectSpin β κ Φ F 0 a r)) := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  exact thermal_filter_limit (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht
    (tendsto_const_nhds (x := ambientSpin F 0 a)) (defectKernel β κ r)
    (defectKernel_integrable β κ r hκ)

include hf in
theorem finiteDefectSpin_shift (a : α) (r : ℝ) {x : Fin d → ℤ} {D : Finset (Fin d → ℤ)}
    (hx : x ∈ D) :
    let ι := quasiInclusion d q
    latticeShift ι x (finiteDefectSpin β κ Φ F a r (shiftRegion (-x) D)) =
      regionToAmbient ι D (boxAverage (boxHamiltonian D q Φ) (defectKernel β κ r)
        (outerSpin F hx a)) := by
  intro ι
  have hk := defectKernel_integrable β κ r hκ
  have hi := flowFilter_integrable (thermalFinite ι Φ (shiftRegion (-x) D))
    (thermalFinite_norm ι Φ hΦ _) (thermalFinite_continuous ι quasiInclusion_norm Φ hq _)
    (defectKernel β κ r) hk (ambientSpin F 0 a)
  have he := thermalFilter_outer ι quasiInclusion_comp Φ hΦ (Finset.Subset.refl D)
    (defectKernel β κ r) hk (outerSpin F hx a)
  rw [outerHam, regionEmbed_self, outerSpin_ambient] at he
  rw [he,finiteDefectSpin,flowFilter,← ContinuousLinearMap.integral_comp_comm _ hi]
  simp only [ι,map_smul,thermalFinite_shift Φ htr,shiftRegion_recover,
    ambientSpin_shift F hf, zero_add,flowFilter]

end StationaryStates.Common
