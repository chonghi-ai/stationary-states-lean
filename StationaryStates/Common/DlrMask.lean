import StationaryStates.Common.DlrRemoteEnergy

/-! Erasing the interior leaves precisely the exterior test coordinates. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

def dlrMask (X : Finset (Fin 2 → ℤ)) (η : IsingOmega) : IsingOmega :=
  fun x => if x ∈ X then 0 else η x

theorem dlrMask_measurable (X : Finset (Fin 2 → ℤ)) : Measurable (dlrMask X) := by
  refine measurable_pi_lambda _ (fun x => ?_)
  by_cases hx : x ∈ X
  · simp only [dlrMask,if_pos hx]
    exact measurable_const
  · simp only [dlrMask,if_neg hx]
    exact measurable_pi_apply x

def dlrJoint (μ : SpinMeasure) (X : Finset (Fin 2 → ℤ)) {Y : Finset (Fin 2 → ℤ)}
    (σ : Config Y 2) (E : Set IsingOmega) : ℝ :=
  (μ : Measure IsingOmega).real (dlrMask X ⁻¹' E ∩ spinCylinderSet Y σ)

end StationaryStates.Common
