import StationaryStates.Common.StepInvariant
import StationaryStates.Common.ExtendBound

/-! Dyadic descent only needs convergence along a subsequence on the dense local union. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {E : Type} [CStarAlgebra E] {d q : ℕ}
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))
    (L : E →L[ℂ] E) (ν : E →L[ℂ] ℂ)

include hdense in
theorem stepInvariant_local_halve (s : ℝ)
    (hdecay : ∀ n A, ∃ j : ℕ → ℕ,
      Tendsto (fun k => (stepOperator L s ^ j k) (ι n A)) atTop (𝓝 0))
    (hinv : ∀ A, ν (ambientExp L (2*s) A) = ν A) :
    ∀ A, ν (ambientExp L s A) = ν A := by
  have h : ν.comp (ambientExp L s) = ν := by
    apply denseBoxes_ext ι hdense
    intro n A
    obtain ⟨j,hj⟩ := hdecay n A
    exact stepDefect_subsequence L ν s hinv (ι n A) j hj
  exact DFunLike.congr_fun h

include hdense in
theorem stepInvariant_local_iff
    (hdecay : ∀ s : ℝ, 0 < s → ∀ n A, ∃ j : ℕ → ℕ,
      Tendsto (fun k => (stepOperator L s ^ j k) (ι n A)) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    (∀ A, ν (ambientExp L θ A) = ν A) ↔ (∀ A, ν (L A) = 0) :=
  ⟨stepInvariant_generator L ν
    (fun s hs => stepInvariant_local_halve ι hdense L ν s (hdecay s hs)) hθ,
    fun h => ambientExp_invariant_of_generator L ν h θ⟩

theorem stepPower_subsequence_of_estimates (s : ℝ) (A : E) (L' : ℕ → E →L[ℂ] E)
    (j : ℕ → ℕ) (hM : ‖stepOperator L s‖ ≤ 1)
    (hN : ∀ᶠ n in atTop, ‖stepOperator (L' n) s‖ ≤ 1)
    (hd : Tendsto (fun n => ((stepOperator (L' n) s)^j n) A) atTop (𝓝 0))
    (he : Tendsto (fun n => (j n : ℝ) * ‖stepOperator L s - stepOperator (L' n) s‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => ((stepOperator L s)^j n) A) atTop (𝓝 0) := by
  have h := hd.norm.add (he.mul_const ‖A‖)
  rw [norm_zero, zero_mul, zero_add] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hN] with n hn
  exact stepOperator_power_compare L (L' n) s hM hn (j n) A

end StationaryStates.Common
