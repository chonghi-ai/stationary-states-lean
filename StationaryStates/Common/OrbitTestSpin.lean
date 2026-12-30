import StationaryStates.Common.OrbitTestKernel
import StationaryStates.Common.QuasiFormula
import StationaryStates.Common.ThermalShift
import StationaryStates.Common.ShiftSites

/-! The half-shifted Gaussian smoothing of the physical spin is
translation covariant, with no extra covariance hypothesis on tests. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {α : Type}
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)


def defectSpin (x : Fin d → ℤ) (a : α) (r : ℝ) : QuasiLocal d q :=
  flowFilter (thermalLimit (quasiInclusion d q) Φ) (defectKernel β κ r) (ambientSpin F x a)

theorem outerSpin_ambient {x : Fin d → ℤ} {Y : Finset (Fin d → ℤ)}
    (hx : x ∈ Y) (a : α) :
    regionToAmbient (quasiInclusion d q) Y (outerSpin F hx a) = ambientSpin F x a :=
  regionToAmbient_comp _ quasiInclusion_comp (Finset.singleton_subset_iff.mpr hx) _

include hf in
theorem ambientSpin_shift (v x : Fin d → ℤ) (a : α) :
    latticeShift (quasiInclusion d q) v (ambientSpin F x a) = ambientSpin F (x+v) a := by
  have hx : x ∈ ({x} : Finset (Fin d → ℤ)) := Finset.mem_singleton_self _
  rw [← outerSpin_ambient F hx, latticeShift_region _ quasiInclusion_norm
    quasiInclusion_comp (quasiInclusion_dense d q), shiftOuterSpin F hf, outerSpin_ambient]

include hΦ hq hR hr htr in
theorem thermalFilter_shift (φ : ℝ → ℂ) (hφ : MeasureTheory.Integrable φ MeasureTheory.volume)
    (v : Fin d → ℤ) (A : QuasiLocal d q) :
    latticeShift (quasiInclusion d q) v
        (flowFilter (thermalLimit (quasiInclusion d q) Φ) φ A) =
      flowFilter (thermalLimit (quasiInclusion d q) Φ) φ (latticeShift (quasiInclusion d q) v A) := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  have hi := flowFilter_integrable (thermalLimit (quasiInclusion d q) Φ)
    (thermal_norm _ quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
      Φ hΦ hq R hr hR S hs ht)
    (thermal_continuous _ quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
      Φ hΦ hq R hr hR S hs ht) φ hφ A
  unfold flowFilter
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  simp only [map_smul, thermalLimit_shift Φ hΦ R hr hR htr]

include hκ hΦ hq hR hr htr hf in
theorem defectSpin_shift (v x : Fin d → ℤ) (a : α) (r : ℝ) :
    latticeShift (quasiInclusion d q) v (defectSpin β κ Φ F x a r) =
      defectSpin β κ Φ F (x+v) a r := by
  unfold defectSpin
  rw [thermalFilter_shift Φ hΦ hq R hR hr htr _ (defectKernel_integrable _ _ _ hκ),
    ambientSpin_shift F hf]

end StationaryStates.Common
