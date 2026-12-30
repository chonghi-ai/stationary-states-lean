import StationaryStates.Common.OuterTrace

/-! Predual intertwiners in the direction of the normalized lift.
The input can be any matrix on the support of the update. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {Ω α : Type} [DecidableEq Ω] [Fintype α] {D Y : Finset Ω} (h : D ⊆ Y) (q : ℕ)
variable (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs D q) (hH : H.IsHermitian)
variable (S : α → LocalObs D q)

theorem timePreGen_inside (A : LocalObs D q) :
    timePreGen β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) (regionEmbed h q A) =
    regionEmbed h q (timePreGen β κ hκ H hH S A) := by
  have hj (a : α) := regionEmbed_integral h q _ (boxJump_pre_integrable β κ hκ H hH (S a) A)
  simp only [timePreGen_apply, map_sub, map_sum, hj]
  simp only [map_smul, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    regionEmbed_boxK h q β κ hκ H hH, regionEmbed_boxJump h q β κ hκ H hH]

theorem clockPreDiff_inside (θ : ℝ) (A : LocalObs D q) :
    clockPreDiff β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) θ (regionEmbed h q A) =
    regionEmbed h q (clockPreDiff β κ hκ H hH S θ A) := by
  rw [clockPreDiff, clockPreDiff, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.id_apply, map_sub]
  exact congrArg (fun X => X - regionEmbed h q A)
    (opExp_intertwine θ _ _ (regionEmbed h q).toAlgHom.toLinearMap
      (timePreGen_inside h q β κ hκ H hH S) A)

end StationaryStates.Common
