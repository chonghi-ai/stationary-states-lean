import StationaryStates.Common.ShiftAmbient

/-! Multiplication and star identities on the completion. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q : ℕ} {D W Z : Finset (Fin d → ℤ)} {v w x : Fin d → ℤ}

variable {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))

include hdense in
theorem shift_dense_eq {F : Type} [TopologicalSpace F] [T2Space F]
    (f g : E → F) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n A, f (ι n A) = g (ι n A)) : f = g := by
  apply hdense.denseRange_val.equalizer hf hg
  funext x
  obtain ⟨n,A,ha⟩ := Set.mem_iUnion.mp x.property
  change f (x : E) = g (x : E)
  rw [← ha, h]

include hiso hcomp hdense

theorem latticeShift_one (v : Fin d → ℤ) : latticeShift ι v 1 = 1 := by
  rw [← map_one (ι 0), latticeShift_box ι hiso hcomp hdense, map_one, map_one, map_one]

theorem latticeShift_star (v : Fin d → ℤ) (A : E) :
    latticeShift ι v (star A) = star (latticeShift ι v A) := by
  apply congrFun (shift_dense_eq ι hdense (fun X => latticeShift ι v (star X))
    (fun X => star (latticeShift ι v X)) ((latticeShift ι v).continuous.comp continuous_star)
      (latticeShift ι v).continuous.star ?_) A
  intro n B
  dsimp only
  rw [← map_star (ι n), latticeShift_box ι hiso hcomp hdense, latticeShift_box ι hiso hcomp hdense,
    map_star, map_star]

theorem latticeShift_mul (v : Fin d → ℤ) (A B : E) :
    latticeShift ι v (A * B) = latticeShift ι v A * latticeShift ι v B := by
  let U := latticeShift ι v
  have hu := U.continuous
  apply congrFun (shift_dense_eq ι hdense (fun X => U (X * B)) (fun X => U X * U B)
    (hu.comp (continuous_id.mul continuous_const)) (hu.mul continuous_const) ?_) A
  intro n C
  apply congrFun (shift_dense_eq ι hdense (fun X => U (ι n C * X)) (fun X => U (ι n C) * U X)
    (hu.comp (continuous_const.mul continuous_id)) (continuous_const.mul hu) ?_) B
  intro m D
  let r := max n m
  have hn : n ≤ r := le_max_left _ _
  have hm : m ≤ r := le_max_right _ _
  dsimp only [U]
  rw [← hcomp hn, ← hcomp hm D, ← map_mul, latticeShift_box ι hiso hcomp hdense,
    latticeShift_box ι hiso hcomp hdense, latticeShift_box ι hiso hcomp hdense, map_mul, map_mul]

end StationaryStates.Common
