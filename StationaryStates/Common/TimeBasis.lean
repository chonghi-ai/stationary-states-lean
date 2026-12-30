import StationaryStates.Common.TimeGenerator

/-! Simultaneous change of coordinates of both Lebesgue integrals and both drifts. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
variable (E : ι → ℝ) (U : unitary (Obs ι))
variable (hd : basisChange U H = diagonal (fun i => (E i : ℂ))) (S : α → Obs ι)

section Frame
include hd

theorem timeGen_basis (A : Obs ι) :
    basisChange U (timeGen β κ hκ H hH S A) =
      energyGen β κ E (fun a => basisChange U (S a)) (basisChange U A) := by
  rw [timeGen_apply, energyGen_apply]
  simp only [map_sub, map_sum, map_mul, basisChange_adjoint,
    boxJump_obs_integral_basis β κ hκ H hH E U hd, boxK_basis β κ hκ H hH E U hd S]

theorem timePreGen_basis (ρ : Obs ι) :
    basisChange U (timePreGen β κ hκ H hH S ρ) =
      energyPreGen β κ E (fun a => basisChange U (S a)) (basisChange U ρ) := by
  rw [timePreGen_apply, energyPreGen_apply]
  simp only [map_sub, map_sum, map_mul, basisChange_adjoint,
    boxJump_pre_integral_basis β κ hκ H hH E U hd, boxK_basis β κ hκ H hH E U hd S]

theorem timeGen_pullback (A : Obs ι) :
    (basisChange U).symm (energyGen β κ E (fun a => basisChange U (S a)) (basisChange U A)) =
      timeGen β κ hκ H hH S A := by
  rw [← timeGen_basis β κ hκ H hH E U hd S A]
  exact (basisChange U).symm_apply_apply _

theorem timePreGen_pullback (ρ : Obs ι) :
    (basisChange U).symm (energyPreGen β κ E (fun a => basisChange U (S a)) (basisChange U ρ)) =
      timePreGen β κ hκ H hH S ρ := by
  rw [← timePreGen_basis β κ hκ H hH E U hd S ρ]
  exact (basisChange U).symm_apply_apply _

include hH hκ in
/-- Two arbitrary spectral enumerations, including rotations within an eigenspace. -/
theorem time_basis_independent (D : ι → ℝ) (V : unitary (Obs ι))
    (hd' : basisChange V H = diagonal (fun i => (D i : ℂ))) (A ρ : Obs ι) :
    let C := basisChange U
    let B := basisChange V
    C.symm (energyGen β κ E (fun a => C (S a)) (C A)) =
      B.symm (energyGen β κ D (fun a => B (S a)) (B A)) ∧
    C.symm (energyPreGen β κ E (fun a => C (S a)) (C ρ)) =
      B.symm (energyPreGen β κ D (fun a => B (S a)) (B ρ)) := by
  dsimp only
  rw [timeGen_pullback β κ hκ H hH E U hd, timeGen_pullback β κ hκ H hH D V hd',
    timePreGen_pullback β κ hκ H hH E U hd, timePreGen_pullback β κ hκ H hH D V hd']
  exact ⟨rfl, rfl⟩

end Frame

theorem timeGen_eq_boxGen :
    timeGen β κ hκ H hH S = boxGen β κ H hH S := by
  apply LinearMap.ext
  intro A
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  rw [timeGen_basis β κ hκ H hH _ _ (box_diagonal H hH), boxGen_basis]

theorem timePreGen_eq_boxPreGen :
    timePreGen β κ hκ H hH S = boxPreGen β κ H hH S := by
  apply LinearMap.ext
  intro ρ
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  rw [timePreGen_basis β κ hκ H hH _ _ (box_diagonal H hH), boxPreGen_basis]

end StationaryStates.Common
