import StationaryStates.Common.EmbedCoefficients

/-! Support for the time integral itself, with no representation assumption. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {Ω α : Type} [DecidableEq Ω] [Fintype α] {X Y Z : Finset Ω} (h : X ⊆ Y) (q : ℕ)
variable (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs X q) (hH : H.IsHermitian)
variable (S : α → LocalObs X q)

theorem timeGen_inside (A : LocalObs X q) :
    timeGen β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) (regionEmbed h q A) =
    regionEmbed h q (timeGen β κ hκ H hH S A) := by
  have hj (a : α) := regionEmbed_integral h q _ (boxJump_obs_integrable β κ hκ H hH (S a) A)
  simp only [timeGen_apply, map_sub, map_sum, hj]
  simp only [map_smul, map_mul,
    ← Matrix.star_eq_conjTranspose, map_star, regionEmbed_boxK h q β κ hκ H hH,
    regionEmbed_boxJump h q β κ hκ H hH]

variable (g : Z ⊆ Y) (hd : Disjoint X Z)
include hd

theorem timeGen_mul_disjoint (C : LocalObs Y q) (B : LocalObs Z q) :
    timeGen β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) (C * regionEmbed g q B) =
    timeGen β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) C * regionEmbed g q B := by
  have hr (f : ℝ → LocalObs Y q) (hf : Integrable f volume) :
      (∫ s, f s) * regionEmbed g q B = ∫ s, f s * regionEmbed g q B := by
    let e := (LinearMap.mulRight ℝ (regionEmbed g q B)).toContinuousLinearMap
    exact (e.integral_comp_comm hf).symm
  rw [timeGen_apply, timeGen_apply, sub_mul, sub_mul, Matrix.sum_mul,
    ← regionEmbed_boxK h q β κ hκ H hH, ← Matrix.mul_assoc,
    (regionEmbed_commute h g hd (boxK β κ H S) B).symm.right_comm C]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  rw [hr _ (boxJump_obs_integrable β κ hκ (regionEmbed h q H)
    (regionEmbed_hermitian h q H hH) (regionEmbed h q (S a)) C)]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  simp only [← regionEmbed_boxJump h q β κ hκ H hH, Matrix.smul_mul, ← Matrix.mul_assoc]
  rw [(regionEmbed_commute h g hd (boxJump β κ s H (S a)) B).symm.right_comm]

theorem timeGen_disjoint (B : LocalObs Z q) :
    timeGen β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) (regionEmbed g q B) = 0 := by
  simpa only [Matrix.one_mul, timeGen_one, Matrix.zero_mul] using
    timeGen_mul_disjoint h q β κ hκ H hH S g hd 1 B

end StationaryStates.Common
