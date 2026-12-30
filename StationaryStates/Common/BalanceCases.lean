import StationaryStates.Common.KMSSymmetry
import StationaryStates.Common.BalanceExample
import StationaryStates.Common.SingularExample

/-! Closed instances of all three conclusions. The tests quantify over the
entire matrix algebra. Neither instance takes any proof parameters. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped ComplexOrder MatrixOrder

theorem exampleRef_conclusions :
    let S := CFC.sqrt exampleRef.mat
    let L := genMap exampleJump exampleDrift
    let P := preGenMap exampleJump exampleDrift
    (∀ A : Obs (Fin 2), P (S * A * S) = S * L A * S) ∧
    IsKMSAdjoint exampleRef L L ∧ P exampleRef.mat = 0 :=
  ⟨preGenMap_sandwich exampleRef exampleJump_balance exampleDrift_balance,
    genMap_kms exampleRef exampleJump_balance exampleDrift_balance,
    preGenMap_stationary exampleRef exampleJump_balance exampleDrift_balance example_driftEq⟩

theorem singularRef_conclusions :
    let S := CFC.sqrt singularRef.mat
    let L := genMap resetOp (halfId (Fin 2))
    let P := preGenMap resetOp (halfId (Fin 2))
    (∀ A : Obs (Fin 2), P (S * A * S) = S * L A * S) ∧
    IsKMSAdjoint singularRef L L ∧ P singularRef.mat = 0 :=
  ⟨preGenMap_sandwich singularRef singularRef_jump singularRef_drift,
    genMap_kms singularRef singularRef_jump singularRef_drift,
    preGenMap_stationary singularRef singularRef_jump singularRef_drift
      (driftEq_clock (V := resetOp) reset_complete)⟩

end StationaryStates.Common
