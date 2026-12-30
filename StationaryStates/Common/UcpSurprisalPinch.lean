import StationaryStates.Batch52

/-! Pinching and partial-trace domination. Pairwise squares of differences
of the diagonal matrix units give the sharp factor d. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem pinching_le (R : Obs ι) (hR : R.PosSemidef) (T : κ → Obs ι) (ht : ∑ i, T i = 1) :
    R ≤ (Fintype.card κ : ℝ) • (∑ i, T i * R * (T i)ᴴ) := by
  have hp (a b : κ) : T a * R * (T b)ᴴ + T b * R * (T a)ᴴ ≤
      T a * R * (T a)ᴴ + T b * R * (T b)ᴴ := by
    apply Matrix.le_iff.mpr
    have he : T a * R * (T a)ᴴ + T b * R * (T b)ᴴ -
        (T a * R * (T b)ᴴ + T b * R * (T a)ᴴ) =
        (T a - T b) * R * (T a - T b)ᴴ := by
      rw [conjTranspose_sub,sub_mul,mul_sub,sub_mul,sub_mul]
      abel
    rw [he]
    exact hR.mul_mul_conjTranspose_same _
  have h₁ (a) : ∑ b, T a * R * (T b)ᴴ = T a * R := by
    rw [← Matrix.mul_sum,← Matrix.conjTranspose_sum,ht,conjTranspose_one,mul_one]
  have h₂ (a) : ∑ b, T b * R * (T a)ᴴ = R * (T a)ᴴ := by
    rw [← Matrix.sum_mul,← Matrix.sum_mul,ht,one_mul]
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => hp a b
  simp only [Finset.sum_add_distrib,h₁,h₂,Finset.sum_const,Finset.card_univ] at h
  rw [← Matrix.sum_mul,ht,one_mul,← Matrix.mul_sum,← Matrix.conjTranspose_sum,ht,
    conjTranspose_one,mul_one,← Finset.smul_sum] at h
  apply le_of_smul_le_smul_left _ (by norm_num : (0:ℝ) < 2)
  rwa [two_smul,two_smul,Nat.cast_smul_eq_nsmul]

variable [DecidableEq κ]

def blockUnit (ι : Type) [Fintype ι] [DecidableEq ι] (a b : κ) : Obs (ι × κ) :=
  rightEmbed ι κ (Matrix.single a b 1)

theorem blockUnit_sum : (∑ a : κ, blockUnit ι a a) = 1 := by
  rw [show (fun a : κ => blockUnit ι a a) =
    fun a => rightEmbed ι κ (Matrix.single a a 1) from rfl]
  rw [← map_sum,Matrix.sum_single_one,map_one]

theorem blockUnit_mul_entry (R : Obs (ι × κ)) (a b : κ) (i j : ι) (u v : κ) :
    (blockUnit ι a b * R) (i,u) (j,v) = if a = u then R (i,b) (j,v) else 0 := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,blockUnit,rightEmbed,Matrix.one_apply,
    Matrix.single_apply,ite_and,Finset.sum_ite_irrel]

theorem blockUnit_pair_entry (R : Obs (ι × κ)) (a b : κ) (i j : ι) (u v : κ) :
    (blockUnit ι a b * R * (blockUnit ι a b)ᴴ) (i,u) (j,v) =
      if a = u ∧ a = v then R (i,b) (j,b) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [blockUnit_mul_entry,Matrix.conjTranspose_apply]
  simp [blockUnit,rightEmbed,Matrix.one_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel,apply_ite (starRingEnd ℂ)]
  split_ifs <;> rfl

end StationaryStates.Common
