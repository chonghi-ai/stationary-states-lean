import StationaryStates.Common.MatchedTransfer

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

def MatchedLimit (T : FiniteSystem d q) (a : ℝ) : Prop :=
  0 < a ∧ ∃ W ω, QuasiDynamics T W ∧
    QuasiEquilibrium T W (gibbsBoxes litBeta Φ hΦ) litBeta (thermalLimit (quasiInclusion d q) Φ) ω ∧ QuasiRate W ω a

theorem matchedLimit_of_mixing {T : FiniteSystem d q} {P : BoxPredual d q} {C a : ℝ}
    (h : QuasiMixingTheorem T P (gibbsBoxes litBeta Φ hΦ) litBeta (thermalLimit (quasiInclusion d q) Φ))
    (ha : 0 < a) (hC : 0 ≤ C) (hm : BoxMixingRate P (gibbsBoxes litBeta Φ hΦ) C (1/2) a) :
    MatchedLimit Φ hΦ T a := by
  obtain ⟨W,hw,_,hrate⟩ := h
  have hm' : BoxMixingRate P (gibbsBoxes litBeta Φ hΦ) (C+1) (1/2) a := by
    intro N hN t ht ρ
    refine (hm N hN t ht ρ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) (Real.exp_pos _).le
  obtain ⟨ω,hω⟩ := hrate _ _ _ (by positivity) (by norm_num) ha hm'
  exact ⟨ha,W,ω,hw,hω⟩

omit [NeZero q] in
include hθ in
theorem matched_clock_positive (hn : ∃ i, F 0 i ≠ 0) :
    0 < (clockFactor litBeta litKappa θ (F 0)) := by
  let M := (1 + 2 * kernelMass (kKernel litBeta)) *
    jumpBudget litBeta litKappa (∑ i, ‖F 0 i‖^2)
  have ht : 0 < ∑ i, ‖F 0 i‖^2 := by
    obtain ⟨i,hi⟩ := hn
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ i,pow_pos (norm_pos_iff.mpr hi) _⟩
  have hp : 0 < M := by
    have h := kernelMass_nonneg (kKernel litBeta)
    have hu : 0 < kernelMass (fKernel litBeta litKappa) := by
      rw [kernelMass,fKernel_integral_norm _ _ litKappa_pos]
      exact Real.exp_pos _
    unfold M jumpBudget
    positivity
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) hp))) hp

end StationaryStates.Common
