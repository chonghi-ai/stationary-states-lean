import StationaryStates.Common.OrbitEntropyWindow
import StationaryStates.Common.OrbitHalfEstimate

/-! Finite entropy production for the regularized restriction. Use the
trace-dual identity directly, so only an observable estimate is needed. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α : Type} [Fintype α]

theorem boxEntropyProduction_bound (β κ : ℝ) (H : Obs ι) (hH : H.IsHermitian)
    (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian) (ρ : Density ι) (n : ℕ)
    {ε : ℝ}
    (h : ∀ B, ‖(ρ.mat * boxGen β κ H hH S B).trace‖ ≤ ε * ‖B‖) :
    let γ := boxGibbs β H hH
    let σ := volumeMix ρ γ n
    |boxEntropyProduction β κ H hH S σ| ≤ ε * ‖entropyX σ.mat γ.mat‖ := by
  intro γ σ
  let P := boxPreGen β κ H hH S
  let X := entropyX σ.mat γ.mat
  have hγ : P γ.mat = 0 := boxPreGen_stationary β κ H hH S hS
  have hp : P σ.mat = (1-volumeMixWeight n) • P ρ.mat :=
    densityMix_invariant ρ γ _ (volumeMix_pos n).le (volumeMix_le_one n) hγ
  change |-(P σ.mat * X).trace.re| ≤ _
  rw [abs_neg]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hp, Matrix.smul_mul, Matrix.trace_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (volumeMix_le_one n))]
  have hd : (P ρ.mat * X).trace = (ρ.mat * boxGen β κ H hH S X).trace :=
    boxGen_dual β κ H hH S ρ.mat X
  rw [hd]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self _ (volumeMix_pos n).le)).trans (h X)

theorem volumeMix_entropy (β κ : ℝ) (hβ : 0 ≤ β) (H : Obs ι) (hH : H.IsHermitian)
    (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian) (ρ : Density ι) {n q : ℕ} [NeZero q]
    {J ε : ℝ} (hJ : 0 ≤ J) (hε : 0 ≤ ε)
    (hγ : gibbsLowerWeight q n β J • (1 : Obs ι) ≤ (boxGibbs β H hH).mat)
    (h : ∀ B, ‖(ρ.mat * boxGen β κ H hH S B).trace‖ ≤ ε * ‖B‖) :
    let σ := volumeMix ρ (boxGibbs β H hH) n
    σ.mat.PosDef ∧
      |boxEntropyProduction β κ H hH S σ| ≤ ε * ((1 + gibbsVolumeRate q β J) * n) := by
  obtain ⟨hp,hw⟩ := volumeMix_window ρ _ hβ hJ hγ
  exact ⟨hp,(boxEntropyProduction_bound β κ H hH S hS ρ n h).trans
    (mul_le_mul_of_nonneg_left hw hε)⟩

end StationaryStates.Common
