import StationaryStates.Common.DirichletWeight
import StationaryStates.Common.UcpPower

/-! A §5. A modular translate at a Gibbs state multiplies an energy
matrix unit by its real exponential, including at repeated levels. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable [Nonempty ι] (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

theorem gibbs_power_ratio {Z : ℝ} (hZ : 0 < Z) (s x y : ℝ) :
    (Real.exp (-β * x) / Z) ^ s * (Real.exp (-β * y) / Z) ^ (-s) =
      Real.exp (-β*s*(x-y)) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
    Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne',
    Real.log_exp, Real.log_exp, ← Real.exp_add]
  congr 1
  ring

theorem thermalConj_entry (s : ℝ) (V : Obs ι) (i j : ι) :
    let U := hH.eigenvectorUnitary
    basisChange U (thermalConj (boxGibbs β H hH).mat s V) i j =
      (Real.exp (-β*s*jumpGap H hH (i,j)) : ℂ) * basisChange U V i j := by
  intro U
  let Z := gibbsZ β hH.eigenvalues
  let D := fun i => Real.exp (-β*hH.eigenvalues i) / Z
  have hd : basisChange U (boxGibbs β H hH).mat = diagonal (fun i => (D i : ℂ)) :=
    boxGibbs_basis β H hH
  have hp (t) := matrixPower_diagonal _ (boxGibbs_faithful β H hH) t U D hd
  rw [thermalConj, map_mul, map_mul, hp, hp, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_right_comm, ← Complex.ofReal_mul, jumpGap]
  dsimp only [D, Z]
  rw [gibbs_power_ratio β (gibbsZ_pos β hH.eigenvalues) s]

include hκ in
theorem thermalConj_boxJump (s u : ℝ) (S : Obs ι) :
    thermalConj (boxGibbs β H hH).mat s (boxJump 0 κ u H S) =
      boxJump (4*β*s) κ u H S := by
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  ext i j : 2
  rw [thermalConj_entry β H hH, boxJump_basis 0 κ hκ u H hH _ _ (box_diagonal H hH),
    boxJump_basis _ κ hκ u H hH _ _ (box_diagonal H hH)]
  simp only [energyJump, energyFilter, Matrix.of_apply, jumpMultiplier, jumpGap,
    fHat_tilt_zero (4*β*s) κ, Complex.ofReal_mul]
  rw [show -(4*β*s) * (hH.eigenvalues i - hH.eigenvalues j) / 4 =
      -β * s * (hH.eigenvalues i - hH.eigenvalues j) by ring]
  ring

end StationaryStates.Common
