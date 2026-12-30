import StationaryStates.Common.BoxCoefficients
import StationaryStates.Common.JumpProbe

/-! Evaluate the original-frame definitions at repeated and opposite energy gaps. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

/-- In a fully degenerate box both filters act at zero frequency only. -/
theorem box_flat_coefficients {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (S : α → Obs (Fin 2)) :
    (∀ (a : α) (s : ℝ), boxJump β κ s 1 (S a) = S a) ∧
    boxX β κ 1 S = ∑ a, (S a)ᴴ * S a ∧ boxR β κ 1 S = boxX β κ 1 S := by
  have hJ (a : α) (s : ℝ) : boxJump β κ s 1 (S a) = S a := by
    rw [boxJump, probe_flat_flow, probe_flat_average _ (fKernel_integrable β κ hκ),
      fKernel_fourier β κ hκ]
    simp [fHat]
  refine ⟨hJ, ?_, ?_⟩
  · simp only [boxX, hJ]
  · have hw : kernelHat gaussianKernel 0 = (wHat 0 : ℂ) := gaussianKernel_fourier 0
    rw [boxR, probe_flat_average _ gaussianKernel_integrable, hw]
    norm_num [wHat]

/-- Both complex phases and the two distinct damping factors occur in the time integral. -/
theorem box_probe_coefficients :
    let C := basisChange probeU
    let J := C (boxJump 1 1 (Real.pi / 4) probeH (jumpProbe ()))
    let p : ℂ := Real.exp (-5 / 2)
    let q : ℂ := Real.exp (-3 / 2)
    J 0 1 = Complex.I * p ∧ J 1 0 = -Complex.I * q ∧
    C (boxX 1 1 probeH jumpProbe) 0 1 = p + q ∧
    C (boxR 1 1 probeH jumpProbe) 0 1 = (Real.exp (-2) : ℂ) * (p + q) := by
  dsimp only
  rw [boxJump_basis 1 1 one_pos _ probeH probeH_hermitian ![1, -1] probeU probeU_diagonalizes,
    boxX_basis 1 1 one_pos probeH probeH_hermitian ![1, -1] probeU probeU_diagonalizes,
    boxR_basis 1 1 one_pos probeH probeH_hermitian ![1, -1] probeU probeU_diagonalizes]
  exact ⟨jumpProbe_phases.1, jumpProbe_phases.2, jumpProbe_averages⟩

end StationaryStates.Common
