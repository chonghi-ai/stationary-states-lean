import StationaryStates.Common.BoxDrift

/-! The half multiplier at zero and the two distinct multipliers at gaps ±2. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

theorem boxK_flat {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (S : α → Obs (Fin 2)) :
    boxK β κ 1 S = (1 / 2 : ℂ) • ∑ a, (S a)ᴴ * S a := by
  have hz : kernelHat (kKernel β) 0 = (1 / 2 : ℂ) := by
    simpa [kernelHat] using kKernel_mass β
  rw [boxK, probe_flat_average _ (kKernel_integrable β), hz,
    (box_flat_coefficients β κ hκ S).2.1]

/-- Use the actual integral at the non-diagonal Hamiltonian and the self-adjoint
input from Batch 14. Both off-diagonal entries of X equal p + q. -/
theorem boxK_probe :
    let B := basisChange probeU (boxK 1 1 probeH jumpProbe)
    let r := (Real.exp (-5 / 2) : ℂ) + (Real.exp (-3 / 2) : ℂ)
    B 0 1 = ((Real.exp (-2) / (1 + Real.exp 1) : ℝ) : ℂ) * r ∧
    B 1 0 = ((Real.exp (-2) / (1 + Real.exp (-1)) : ℝ) : ℂ) * r := by
  let E : Fin 2 → ℝ := ![1, -1]
  let F := fun a => basisChange probeU (jumpProbe a)
  have h : energyX 1 1 E F 0 1 = (Real.exp (-5 / 2) : ℂ) + (Real.exp (-3 / 2) : ℂ) :=
    jumpProbe_averages.1
  have hx : energyX 1 1 E F 1 0 = (Real.exp (-5 / 2) : ℂ) + (Real.exp (-3 / 2) : ℂ) := by
    rw [← (energyX_hermitian 1 1 E F).apply 1 0]
    rw [h, Complex.star_def, map_add, Complex.conj_ofReal, Complex.conj_ofReal]
  dsimp only
  rw [boxK_basis 1 1 one_pos probeH probeH_hermitian E probeU probeU_diagonalizes]
  change energyK 1 1 E F 0 1 = _ ∧ energyK 1 1 E F 1 0 = _
  simp only [energyK, energyFilter, Matrix.of_apply, h, hx]
  norm_num [kHat, wHat, E]

end StationaryStates.Common
