import StationaryStates.Common.EnergyAverage

/-! Both off-diagonal examples use exactly the self-adjoint input of Batch 08. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

/-- Zero gap: the off-diagonal entry survives averaging. -/
theorem gapProbe_average_zero :
    let V := fun s => energyJump 1 1 s ![0, 0] (gapProbe ())
    (∫ s : ℝ, (V s)ᴴ * V s ∂gaussianReal 0 1) 1 0 = 1 := by
  have h := energyR_gaussian_average 1 1 ![0, 0] gapProbe
  rw [Fintype.sum_unique] at h
  exact (congrArg (fun A : Obs (Fin 2) => A 1 0) h.symm).trans (gapProbe_zero 0).2.2.1

/-- Gap one: the average is R and differs from the time-zero square. -/
theorem gapProbe_average_one :
    let V := fun s => energyJump 1 1 s ![0, 1] (gapProbe ())
    let M := ∫ s : ℝ, (V s)ᴴ * V s ∂gaussianReal 0 1
    M 1 0 = (Real.exp (-3 / 4) : ℂ) ∧
      ((V 0)ᴴ * V 0) 1 0 = (Real.exp (-1 / 4) : ℂ) ∧ M ≠ (V 0)ᴴ * V 0 := by
  intro V M
  have h := energyR_gaussian_average 1 1 ![0, 1] gapProbe
  rw [Fintype.sum_unique] at h
  have hx : energyX 1 1 ![0, 1] gapProbe = (V 0)ᴴ * V 0 := by
    rw [energyX, Fintype.sum_unique]
  have hm : M = energyR 1 1 ![0, 1] gapProbe := h.symm
  rw [hm, ← hx]
  exact ⟨gapProbe_one_entries.2.1, gapProbe_one_entries.1, gapProbe_R_ne_X⟩

end StationaryStates.Common
