import StationaryStates.Common.OrbitWeak
import StationaryStates.Common.UcpDlrRepresents

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ν ω : QuasiLocal 2 2 →L[ℂ] ℂ} {p : DlrLaw}
    {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}

def lawShift (z : Fin 2 → ℤ) (p : DlrLaw) : DlrLaw :=
  fun Y σ => p (shiftRegion z Y) ((configPullback Y (-z) 2).symm σ)

abbrev TIClassical := {p : DlrLaw // DlrProbability p ∧ ∀ z, lawShift z p = p}

theorem DlrRepresents.translate (h : DlrRepresents p ν) (z : Fin 2 → ℤ) :
    DlrRepresents (lawShift z p) (ν.comp (latticeShift (quasiInclusion 2 2) z)) := by
  intro Y A
  rw [ContinuousLinearMap.comp_apply,latticeShift_region (quasiInclusion 2 2) quasiInclusion_norm
    quasiInclusion_comp (quasiInclusion_dense 2 2),h]
  refine Fintype.sum_equiv (configPullback Y (-z) 2) _ _ fun σ => ?_
  rw [lawShift,Equiv.symm_apply_apply,interactionTransport_apply]
  rfl

theorem DlrRepresents.invariant (h : DlrRepresents p ν) (hν : QuasiState ν) :
    QuasiInvariant ν ↔ ∀ z, lawShift z p = p := by
  constructor
  · intro hi z
    have hu := h.translate z
    rw [show ν.comp (latticeShift (quasiInclusion 2 2) z) = ν from
      ContinuousLinearMap.ext (hi z)] at hu
    exact (hu.law hν).symm.trans (h.law hν)
  · intro hp z A
    have hu := h.translate z
    rw [hp z] at hu
    exact DFunLike.congr_fun (hu.unique h) A

end StationaryStates.Common
