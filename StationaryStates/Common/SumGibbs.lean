import StationaryStates.Batch17

/-! Exponentiate one total generator and its trace predual on a fixed algebra.
No factorization into the individual sites enters these identities. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem opExp_gibbs (s : ℝ) (M P : Obs ι →ₗ[ℂ] Obs ι) (γ : Obs ι)
    (hd : IsTraceDual M P) (h1 : M 1 = 0) (hγ : P γ = 0) :
    let T := opExp s M
    let U := opExp s P
    IsTraceDual T U ∧ T 1 = 1 ∧ U γ = γ ∧
    ∀ A, (γ * T A).trace = (γ * A).trace := by
  have he := opExp_dual s M P hd
  have hu := opExp_fixed s P γ hγ
  refine ⟨he, opExp_fixed s M 1 h1, hu, fun A => ?_⟩
  rw [← he γ A, hu]

omit [DecidableEq ι] in
theorem opExp_of_zero (s : ℝ) :
    opExp s (0 : Obs ι →ₗ[ℂ] Obs ι) = LinearMap.id := by
  apply LinearMap.ext
  intro A
  exact opExp_fixed s _ A rfl

end StationaryStates.Common
