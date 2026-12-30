import StationaryStates.Common.FarSum
import StationaryStates.Common.OverlapProbe

/-! Check the general result on two explicitly noncommuting far terms. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {Ω : Type} [DecidableEq Ω] {X Y : Finset Ω} {q : ℕ}

theorem adObs_supported (h : X ⊆ Y) (V : LocalObs X q) :
    BoxSupported h (adObs (regionEmbed h q V)) := by
  constructor
  · intro A
    exact ⟨V * A - A * V, by rw [adObs_apply, map_sub, map_mul, map_mul]⟩
  · intro A B
    rw [adObs_apply, adObs_apply, sub_mul, ← Matrix.mul_assoc,
      (regionEmbed_commute h Finset.sdiff_subset Finset.disjoint_sdiff V B).symm.right_comm]

theorem far_overlap_check {h : X ⊆ Y} {Q : LocalObs Y 2 →ₗ[ℂ] LocalObs Y 2}
    (hQ : BoxSupported h Q) (h1 : Q 1 = 0) {x : Ω} (g : ({x} : Finset Ω) ⊆ Y)
    (hx : x ∉ X) (s : ℝ) :
    let Z := regionEmbed g 2 (singleAlgebra x 2 probeZ)
    let V := regionEmbed g 2 (singleAlgebra x 2 spinFlip)
    let T := fun b : Bool => if b then adObs Z else adObs V
    let L' := farSum Finset.univ (fun _ => ({x} : Finset Ω)) T X
    L' = adObs Z + adObs V ∧ adObs Z (adObs V Z) ≠ adObs V (adObs Z Z) ∧
    Q.comp L' = L'.comp Q ∧ Q.comp (opExp s L') = (opExp s L').comp Q ∧
    ∀ A : LocalObs (Y \ X) 2,
      Q (opExp s L' (regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) 2 A)) = 0 := by
  intro Z V T L'
  let D := fun _ : Bool => ({x} : Finset Ω)
  let hD : ∀ i, D i ⊆ Y := fun _ => g
  have ht : ∀ i ∈ Finset.univ, BoxSupported (hD i) (T i) := by
    intro i _
    cases i
    · exact adObs_supported g (singleAlgebra x 2 spinFlip)
    · exact adObs_supported g (singleAlgebra x 2 probeZ)
  refine ⟨?_, adObs_overlap_embedded g, farSum_commute _ D hD T ht hQ,
    farSum_exp_commute _ D hD T ht hQ s, farSum_exp_kill _ D hD T ht hQ h1 s⟩
  have hd : Disjoint X ({x} : Finset Ω) := by simp [hx]
  simp [L', farSum, hd, T]

end StationaryStates.Common
