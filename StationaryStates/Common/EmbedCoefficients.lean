import StationaryStates.Common.EmbedAverage

/-! Each coefficient is computed with the Hamiltonian of X, including on Y. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {Ω α : Type} [DecidableEq Ω] [Fintype α] {X Y Z : Finset Ω} (h : X ⊆ Y) (q : ℕ)
variable (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs X q) (hH : H.IsHermitian)
variable (S : α → LocalObs X q)

include hH in
theorem regionEmbed_hermitian : (regionEmbed h q H).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, hH.eq]

include hκ hH

theorem regionEmbed_boxJump (s : ℝ) (A : LocalObs X q) :
    regionEmbed h q (boxJump β κ s H A) =
      boxJump β κ s (regionEmbed h q H) (regionEmbed h q A) := by
  rw [boxJump, boxJump, regionEmbed_evolution,
    regionEmbed_average h q H hH _ (fKernel_integrable β κ hκ)]

theorem regionEmbed_boxX :
    regionEmbed h q (boxX β κ H S) =
      boxX β κ (regionEmbed h q H) (fun a => regionEmbed h q (S a)) := by
  simp only [boxX, map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    regionEmbed_boxJump h q β κ hκ H hH]

theorem regionEmbed_boxK :
    regionEmbed h q (boxK β κ H S) =
      boxK β κ (regionEmbed h q H) (fun a => regionEmbed h q (S a)) := by
  rw [boxK, boxK, regionEmbed_average h q H hH _ (kKernel_integrable β),
    regionEmbed_boxX h q β κ hκ H hH]

end StationaryStates.Common
