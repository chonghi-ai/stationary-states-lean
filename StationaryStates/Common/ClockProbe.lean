import StationaryStates.Common.BoxClock

/-! Simultaneous change of frame for the two clock maps at the complex probe. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.Elementwise

theorem opExp_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) (L D : Obs ι →ₗ[ℂ] Obs ι) (U : unitary (Obs ι))
    (h : ∀ A, basisChange U (L A) = D (basisChange U A)) (A : Obs ι) :
    basisChange U (opExp θ L A) = opExp θ D (basisChange U A) := by
  let e := ((basisChange U).toAlgEquiv.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hp (n : ℕ) : basisChange U ((L ^ n) A) = (D ^ n) (basisChange U A) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      rfl
    | succ n ih =>
      rw [pow_succ' L, pow_succ' D, Module.End.mul_apply, Module.End.mul_apply, h, ih]
  have hs := e.hasSum (opExp_hasSum θ L A)
  refine hs.unique ((opExp_hasSum θ D (basisChange U A)).congr_fun ?_)
  intro n
  rw [map_smul]
  exact congrArg (fun B : Obs ι => ((n.factorial : ℝ)⁻¹ * θ ^ n) • B) (hp n)

theorem clock_probe_exp (θ : ℝ) (A ρ : Obs (Fin 2)) :
    let C := basisChange probeU
    let F := fun _ : Unit => (!![1, 1; 1, 1] : Obs (Fin 2))
    let E : Fin 2 → ℝ := ![1, -1]
    C (clockUpdate 1 1 one_pos probeH probeH_hermitian jumpProbe θ A) =
      opExp θ (energyGen 1 1 E F) (C A) ∧
    C (clockPreUpdate 1 1 one_pos probeH probeH_hermitian jumpProbe θ ρ) =
      opExp θ (energyPreGen 1 1 E F) (C ρ) := by
  dsimp only [clockUpdate, clockPreUpdate]
  constructor
  · apply opExp_basis
    intro B
    simpa only [jumpProbe_basis] using
      timeGen_basis 1 1 one_pos probeH probeH_hermitian ![1, -1] probeU probeU_diagonalizes jumpProbe B
  · apply opExp_basis
    intro σ
    simpa only [jumpProbe_basis] using
      timePreGen_basis 1 1 one_pos probeH probeH_hermitian ![1, -1] probeU probeU_diagonalizes jumpProbe σ

end StationaryStates.Common
