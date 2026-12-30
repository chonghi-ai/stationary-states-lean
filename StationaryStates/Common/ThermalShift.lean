import StationaryStates.Common.ShiftStar
import StationaryStates.Common.ThermalLR

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q]
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    {X D D' : Finset (Fin d → ℤ)}
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S)
    (ht : SiteStrength Φ S)
variable (htr : InteractionTranslates Φ)

include htr in
theorem thermalPhase_shift (v : Fin d → ℤ) (D : Finset (Fin d → ℤ)) (t : ℝ) :
    latticeShift (quasiInclusion d q) v (thermalPhase (quasiInclusion d q) Φ D t) =
      thermalPhase (quasiInclusion d q) Φ (shiftRegion v D) t := by
  rw [thermalPhase, latticeShift_region (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q), shiftPhase, shiftHamiltonian Φ htr]
  rfl

include htr in
theorem thermalFinite_shift (v : Fin d → ℤ) (D : Finset (Fin d → ℤ)) (A : QuasiLocal d q) (t : ℝ) :
    latticeShift (quasiInclusion d q) v (thermalFinite (quasiInclusion d q) Φ D A t) =
      thermalFinite (quasiInclusion d q) Φ (shiftRegion v D) (latticeShift (quasiInclusion d q) v A) t := by
  simp only [thermalFinite,latticeShift_mul (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q),thermalPhase_shift Φ htr]

include htr hΦ hr hR in
theorem thermalLimit_shift (v : Fin d → ℤ) (A : QuasiLocal d q) (t : ℝ) :
    latticeShift (quasiInclusion d q) v (thermalLimit (quasiInclusion d q) Φ A t) =
      thermalLimit (quasiInclusion d q) Φ (latticeShift (quasiInclusion d q) v A) t := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  apply tendsto_nhds_unique_of_eventuallyEq
    (((latticeShift (quasiInclusion d q) v).continuous.tendsto _).comp
      (thermal_tendsto (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
    Φ hΦ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) R hr hR S hs ht A t))
    ((thermal_tendsto (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
    Φ hΦ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) R hr hR S hs ht _ t).comp (shiftRegion_cofinal v))
  exact Eventually.of_forall fun D => thermalFinite_shift Φ htr v D A t

end StationaryStates.Common
