import StationaryStates.Batch37

/-! The norm estimate in A L948. Only the scalar exterior is infinite. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem three_region_norm {ι H κ : Type} [Fintype ι] [DecidableEq ι] [Fintype H]
    (ν : Obs ι →L[ℂ] ℂ) (hν : ‖ν‖ ≤ 1)
    (D : H → Obs ι) (J : Finset κ) (Y : κ → Obs ι) (w : κ → ℂ)
    (hw : Summable (fun y => ‖w y‖)) :
    ‖(∑ x, ν (D x)) - (∑ y ∈ J, ν (Y y)) - (∑' y, w y)‖ ≤
      (∑ x, ‖D x‖) + (∑ y ∈ J, ‖Y y‖) + (∑' y, ‖w y‖) := by
  have hv (B : Obs ι) : ‖ν B‖ ≤ ‖B‖ :=
    (ν.le_opNorm B).trans ((mul_le_mul_of_nonneg_right hν (norm_nonneg B)).trans_eq (one_mul _))
  have hi := (norm_sum_le Finset.univ (fun x => ν (D x))).trans
    (Finset.sum_le_sum fun x _ => hv (D x))
  have hj := (norm_sum_le J (fun y => ν (Y y))).trans
    (Finset.sum_le_sum fun y _ => hv (Y y))
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_tsum_le_tsum_norm hw))
  exact (norm_sub_le _ _).trans (add_le_add hi hj)

end StationaryStates.Common
