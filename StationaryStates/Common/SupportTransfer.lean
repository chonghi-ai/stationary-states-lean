import StationaryStates.Batch18

/-! Intertwining through an operator exponential and through ordinary trace duality. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.Elementwise

/-- The linear map can be an embedding or right multiplication by a fixed matrix. -/
theorem opExp_intertwine {ι κ : Type} [Fintype ι] [Fintype κ] (t : ℝ)
    (L : Obs ι →ₗ[ℂ] Obs ι) (M : Obs κ →ₗ[ℂ] Obs κ) (j : Obs ι →ₗ[ℂ] Obs κ)
    (hj : ∀ A, M (j A) = j (L A)) (A : Obs ι) :
    opExp t M (j A) = j (opExp t L A) := by
  let e := (j.restrictScalars ℝ).toContinuousLinearMap
  have hp (n : ℕ) : (M ^ n) (j A) = j ((L ^ n) A) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      rfl
    | succ n ih =>
      rw [pow_succ' M, pow_succ' L, Module.End.mul_apply, Module.End.mul_apply, ih, hj]
  have hs := e.hasSum (opExp_hasSum t L A)
  refine (opExp_hasSum t M (j A)).unique (hs.congr_fun ?_)
  intro n
  rw [map_smul]
  exact congrArg (fun B : Obs κ => ((n.factorial : ℝ)⁻¹ * t ^ n) • B) (hp n)

variable {Ω : Type} [DecidableEq Ω] {X Y : Finset Ω} {q : ℕ}

theorem partialTrace_intertwine (h : X ⊆ Y)
    (L P : LocalObs X q →ₗ[ℂ] LocalObs X q) (M D : LocalObs Y q →ₗ[ℂ] LocalObs Y q)
    (hl : IsTraceDual L P) (hm : IsTraceDual M D)
    (hi : ∀ A, M (regionEmbed h q A) = regionEmbed h q (L A)) (R : LocalObs Y q) :
    partialTrace h q (D R) = P (partialTrace h q R) := by
  apply eq_of_trace_tests
  intro A
  rw [partialTrace_pairing, hm, hi, hl, partialTrace_pairing]

theorem partialTrace_kill (h : X ⊆ Y) (M D : LocalObs Y q →ₗ[ℂ] LocalObs Y q)
    (hm : IsTraceDual M D) (hk : ∀ B, M (regionEmbed h q B) = 0) (R : LocalObs Y q) :
    partialTrace h q (D R) = 0 := by
  apply eq_of_trace_tests
  intro B
  rw [partialTrace_pairing, hm, hk, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero,
    Matrix.trace_zero]

theorem partialTrace_fix (h : X ⊆ Y) (M D : LocalObs Y q →ₗ[ℂ] LocalObs Y q)
    (hm : IsTraceDual M D) (hf : ∀ B, M (regionEmbed h q B) = regionEmbed h q B)
    (R : LocalObs Y q) :
    partialTrace h q (D R) = partialTrace h q R := by
  apply eq_of_trace_tests
  intro B
  rw [partialTrace_pairing, hm, hf, partialTrace_pairing]

end StationaryStates.Common
