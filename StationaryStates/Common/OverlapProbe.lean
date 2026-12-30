import StationaryStates.Batch19

/-! A pair of maps on one shared site can fail to commute, even if both kill the unit. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {ι : Type} [Fintype ι]

def adObs (V : Obs ι) : Obs ι →ₗ[ℂ] Obs ι :=
  LinearMap.mulLeft ℂ V - LinearMap.mulRight ℂ V

theorem adObs_apply (V A : Obs ι) : adObs V A = V * A - A * V := rfl

theorem adObs_one [DecidableEq ι] (V : Obs ι) : adObs V 1 = 0 := by
  rw [adObs_apply, Matrix.mul_one, Matrix.one_mul, sub_self]

theorem adObs_overlap_ne :
    adObs probeZ (adObs spinFlip probeZ) ≠ adObs spinFlip (adObs probeZ probeZ) := by
  intro he
  have e := congrArg (fun A : Obs (Fin 2) => A 0 1) he
  simp only [adObs_apply, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two] at e
  norm_num [probeZ, spinFlip] at e

theorem adObs_overlap_embedded {Ω : Type} [DecidableEq Ω] {Y : Finset Ω} {x : Ω}
    (h : ({x} : Finset Ω) ⊆ Y) :
    let Z := regionEmbed h 2 (singleAlgebra x 2 probeZ)
    let X := regionEmbed h 2 (singleAlgebra x 2 spinFlip)
    adObs Z (adObs X Z) ≠ adObs X (adObs Z Z) := by
  intro Z X he
  apply adObs_overlap_ne
  apply (singleAlgebra x 2).injective
  apply regionEmbed_injective h 2
  simpa only [Z, X, adObs_apply, map_sub, map_mul] using he

end StationaryStates.Common
