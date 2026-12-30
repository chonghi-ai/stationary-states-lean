import StationaryStates.Common.StepOperator

/-! From invariance at twice the update time to invariance at the update time. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology

variable {E : Type} [CStarAlgebra E] (L : E →L[ℂ] E)

def stepDefect (ν : E →L[ℂ] ℂ) (s : ℝ) : E →L[ℂ] ℂ :=
  ν - ν.comp (ambientExp L s)

theorem stepDefect_apply (ν : E →L[ℂ] ℂ) (s : ℝ) (A : E) :
    stepDefect L ν s A = ν A - ν (ambientExp L s A) := rfl

variable (ν : E →L[ℂ] ℂ) (s : ℝ) (hinv : ∀ A, ν (ambientExp L (2*s) A) = ν A)

include hinv in
theorem stepDefect_after (A : E) :
    stepDefect L ν s (ambientExp L s A) = -stepDefect L ν s A := by
  rw [stepDefect_apply, stepDefect_apply, ← ContinuousLinearMap.mul_apply,
    ← ambientExp_add, ← two_mul, hinv, neg_sub]

include hinv in
theorem stepDefect_step (A : E) :
    stepDefect L ν s (stepOperator L s A) = -stepDefect L ν s A := by
  rw [stepOperator_apply, map_smul, map_sub, stepDefect_after L ν s hinv, smul_eq_mul]
  ring

include hinv in
theorem stepDefect_norm_pow (A : E) (j : ℕ) :
    ‖stepDefect L ν s ((stepOperator L s ^ j) A)‖ = ‖stepDefect L ν s A‖ := by
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ j ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, stepDefect_step L ν s hinv, norm_neg, ih]

include hinv in
theorem stepDefect_subsequence (A : E) (j : ℕ → ℕ)
    (h : Tendsto (fun n => ((stepOperator L s) ^ j n) A) atTop (𝓝 0)) :
    ν (ambientExp L s A) = ν A := by
  have ht := (((stepDefect L ν s).continuous.tendsto _).comp h).norm
  have hn : Tendsto (fun _ : ℕ => ‖stepDefect L ν s A‖) atTop (𝓝 0) := by
    rw [map_zero, norm_zero] at ht
    exact ht.congr' (Eventually.of_forall fun n => stepDefect_norm_pow L ν s hinv A (j n))
  have he := tendsto_nhds_unique hn tendsto_const_nhds
  exact (sub_eq_zero.mp (norm_eq_zero.mp he.symm)).symm

theorem stepInvariant_halve
    (hdecay : ∀ A : E, Tendsto (fun j : ℕ => (stepOperator L s ^ j) A) atTop (𝓝 0))
    (h2 : ∀ A, ν (ambientExp L (2*s) A) = ν A) :
    ∀ A, ν (ambientExp L s A) = ν A :=
  fun A => stepDefect_subsequence L ν s h2 A id (hdecay A)

theorem stepInvariant_dyadic
    (hhalf : ∀ s : ℝ, 0 < s → (∀ A, ν (ambientExp L (2*s) A) = ν A) →
      ∀ A, ν (ambientExp L s A) = ν A)
    {θ : ℝ} (hθ : 0 < θ) (hθinv : ∀ A, ν (ambientExp L θ A) = ν A) (k : ℕ) :
    ∀ A, ν (ambientExp L (θ * (1/2 : ℝ)^k) A) = ν A := by
  induction k with
  | zero => rw [pow_zero,mul_one]; exact hθinv
  | succ k ih =>
    apply hhalf _ (by positivity)
    rw [show 2 * (θ * (1/2:ℝ)^(k+1)) = θ * (1/2:ℝ)^k by rw [pow_succ]; ring]
    exact ih

end StationaryStates.Common
