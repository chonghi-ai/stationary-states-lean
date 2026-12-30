import StationaryStates.Batch21

/-! The same two-by-two matrix separates the two norm conventions. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

def allOnesProbe : Obs (Fin 2) := Matrix.of fun _ _ => 1

open scoped Matrix.Norms.Elementwise in
theorem allOnesProbe_entry_norm : ‖allOnesProbe‖ = 1 := by
  apply le_antisymm
  · exact (Matrix.norm_le_iff zero_le_one).mpr fun i j => by simp [allOnesProbe]
  · simpa only [allOnesProbe, Matrix.of_apply, norm_one] using
      (Matrix.norm_entry_le_entrywise_sup_norm allOnesProbe (i := 0) (j := 0))

open scoped Matrix.Norms.L2Operator in
theorem allOnesProbe_op_norm : ‖allOnesProbe‖ = 2 := by
  have hJ : allOnesProbe ≠ 0 := by
    intro e
    have h := congrArg (fun A : Obs (Fin 2) => A 0 0) e
    simp [allOnesProbe] at h
  have hm : allOnesProbeᴴ * allOnesProbe = (2 : ℂ) • allOnesProbe := by
    apply Matrix.ext
    intro i j
    norm_num [allOnesProbe, Matrix.mul_apply, Fin.sum_univ_two]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self allOnesProbe
  rw [hm, norm_smul] at h
  norm_num at h
  exact (h.resolve_right hJ).symm

end StationaryStates.Common
