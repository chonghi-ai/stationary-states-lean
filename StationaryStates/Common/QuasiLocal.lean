import StationaryStates.Common.BoxTailNorm
import StationaryStates.Common.CStarCompletion

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

/-- The separated completion identifies two finite tails exactly when they
eventually have identical entries. No topology from the product is used. -/
abbrev QuasiLocal (d q : ℕ) [NeZero q] := Completion (BoxTail d q)

def quasiLocalCStar (d q : ℕ) [NeZero q] : CStarAlgebra (QuasiLocal d q) :=
  completionCStar boxTail_norm_star boxTail_cstar
attribute [instance] quasiLocalCStar

variable {d q : ℕ} [NeZero q]

def tailClass (x : BoxTail d q) : QuasiLocal d q := x

theorem tailClass_norm (x : BoxTail d q) : ‖tailClass x‖ = ‖x‖ :=
  Completion.norm_coe x

theorem tailClass_star (x : BoxTail d q) : tailClass (star x) = star (tailClass x) :=
  (Completion.map_coe (preStar_uniform boxTail_norm_star) x).symm

theorem tailClass_eq_iff (x y : BoxTail d q) : tailClass x = tailClass y ↔
    ∀ᶠ n in atTop, boxEval n x = boxEval n y := by
  rw [← dist_eq_zero]
  change dist (x : Completion (BoxTail d q)) (y : Completion (BoxTail d q)) = 0 ↔ _
  rw [Completion.dist_eq, dist_eq_norm]
  constructor
  · intro h
    filter_upwards [boxTail_norm_eval (x-y)] with n hn
    rw [hn, map_sub, norm_eq_zero, sub_eq_zero] at h
    exact h
  · intro h
    obtain ⟨n,hn,he⟩ := ((boxTail_norm_eval (x-y)).and h).exists
    rw [hn,map_sub,he,sub_self,norm_zero]

theorem tailClass_rep {r : ℕ} (A : LocalObs (latticeBox d r) q) :
    ‖tailClass (boxRep A)‖ = ‖A‖ := by
  rw [tailClass_norm]
  exact boxTailSize_rep (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) A

theorem tailClass_exists (x : BoxTail d q) :
    ∃ n A, tailClass x = tailClass (boxRep (d := d) (q := q) (r := n) A) := by
  obtain ⟨m,hm⟩ := (boxEval_eventual x).exists
  refine ⟨m, boxEval m x, (tailClass_eq_iff _ _).mpr ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [boxEval_rep hn, hm n hn]

end StationaryStates.Common
