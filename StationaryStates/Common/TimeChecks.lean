import StationaryStates.Common.TimeGenerator

/-! The degenerate box and an explicit failure of drift cancellation at time zero. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- With a scalar Hamiltonian the two jumps reduce to ordinary finite sums. -/
theorem time_flat {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (S : α → Obs (Fin 2)) (A ρ : Obs (Fin 2)) :
    let D := (1 / 2 : ℂ) • ∑ a, (S a)ᴴ * S a
    timeGen β κ hκ 1 Matrix.isHermitian_one S A =
      (∑ a, (S a)ᴴ * A * S a) - D * A - A * D ∧
    timePreGen β κ hκ 1 Matrix.isHermitian_one S ρ =
      (∑ a, S a * ρ * (S a)ᴴ) - D * ρ - ρ * D := by
  intro D
  have hD : Dᴴ = D := by
    simp [D, Matrix.conjTranspose_sum]
  have hK : boxK β κ 1 S = D := boxK_flat β κ hκ S
  have hw (B : Obs (Fin 2)) : (∫ s : ℝ, gaussianKernel s • B) = B := by
    rw [gaussianKernel_smul_integral (fun _ => B)]
    simp
  simp only [timeGen_apply, timePreGen_apply, (box_flat_coefficients β κ hκ S).1,
    hK, hD, hw, and_self]

/-- The (0,1) energy entry is strictly damped by averaging, so X differs from R. -/
theorem time_probe_ne : boxX 1 1 probeH jumpProbe ≠ boxR 1 1 probeH jumpProbe := by
  intro he
  have h := box_probe_coefficients.2.2.1
  rw [he, box_probe_coefficients.2.2.2] at h
  have hp : (Real.exp (-5 / 2) : ℂ) + (Real.exp (-3 / 2) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hh : (Real.exp (-2) : ℂ) = 1 :=
    mul_right_cancel₀ hp (h.trans (one_mul _).symm)
  exact (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)).ne
    (Complex.ofReal_injective (hh.trans Complex.ofReal_one.symm))

end StationaryStates.Common
