import StationaryStates.Common.DirichletWeight

/-! A Lemma 5.1. The two crossed terms recombine inside the Gibbs
sandwich. This calculation does not require a fourth root or an inverse. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

variable [Nonempty ι] (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (hh : ∀ v : ℝ, kernelHat φ v = (entropySymbol β 0 v : ℂ))

include hh in
theorem dirichlet_cross_piece (S B : Obs ι) (p q : ι × ι) :
    let G := CFC.sqrt (boxGibbs β H hH).mat
    let V := jumpPiece H hH S p
    let W := jumpPiece H hH S q
    let x := jumpGap H hH p
    let y := jumpGap H hH q
    G * (dirichletWeight gaussianKernel β κ x y • (V * B * W)) * G =
      (dirichletWeight φ 0 κ x y • (V * (G * B) * W)) * G +
        G * (dirichletWeight φ 0 κ x y • (V * (B * G) * W)) := by
  intro G V W x y
  have h₁ : V * (G * B) * W * G =
      (Real.exp (β*x/2) : ℂ) • (G * (V * B * W) * G) := by
    rw [← mul_assoc V, jumpPiece_gibbs_left β H hH S p]
    simp only [smul_mul_assoc, Matrix.mul_assoc]
    rfl
  have h₂ : G * (V * (B * G) * W) =
      (Real.exp (-β*y/2) : ℂ) • (G * (V * B * W) * G) := by
    rw [mul_assoc V (B * G), mul_assoc B, jumpPiece_gibbs_right β H hH S q]
    simp only [mul_smul_comm, Matrix.mul_assoc]
    rfl
  rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h₁, h₂,
    dirichlet_weight_relation β κ φ hh, Complex.ofReal_add, ← smul_smul, add_smul,
    smul_add]

include hh hφ hκ in
theorem dirichlet_cross (S B : Obs ι) :
    let G := CFC.sqrt (boxGibbs β H hH).mat
    G * dirichletAverage gaussianKernel β κ H S B * G =
      dirichletAverage φ 0 κ H S (G * B) * G +
        G * dirichletAverage φ 0 κ H S (B * G) := by
  intro G
  rw [(dirichlet_average_expansion β κ hκ H hH _ gaussianKernel_integrable S B).2,
    (dirichlet_average_expansion 0 κ hκ H hH φ hφ S (G * B)).2,
    (dirichlet_average_expansion 0 κ hκ H hH φ hφ S (B * G)).2]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    dirichlet_cross_piece β κ H hH φ hh S B p q

theorem gibbs_anticommutator_injective (X Y : Obs ι)
    (he : let G := CFC.sqrt (boxGibbs β H hH).mat
          X * G + G * X = Y * G + G * Y) : X = Y := by
  let U := hH.eigenvectorUnitary
  have hd := congrArg (basisChange U) he
  simp only [map_add, map_mul, U, boxGibbs_sqrt_basis, energyGibbs_sqrt] at hd
  apply EquivLike.injective (basisChange U)
  ext i j : 2
  have hp (k : ι) : 0 < gibbsEntryRoot β hH.eigenvalues k :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (gibbsZ_pos _ _))
  have ha := congrArg (fun A : Obs ι => A i j) hd
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at ha
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (add_pos (hp j) (hp i)).ne')
  rw [Complex.ofReal_add, mul_add, mul_add]
  simpa only [U, mul_comm ((gibbsEntryRoot β hH.eigenvalues i : ℝ) : ℂ)] using ha

end StationaryStates.Common
