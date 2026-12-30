import StationaryStates.Common.BalanceStep

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q]
    (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {R j : ℕ}
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)
    (e : ℕ → ℝ) (c : ℝ)
    {i l n N : ℕ} {b cB cA : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ cB) (hA : 0 ≤ cA)
    (hsize : EntropySize β Φ hμ c) (hsmall : FiniteRateBound T β Φ b)
    (hbal : BoxBalance T β Φ hμ e c R cB cA)
    (hd : 1 ≤ d) (hR : 1 ≤ R) (he : ∀ j, 0 ≤ e j)
    {L : ℕ → ℕ} (hscale : ScaleCriterion d R c e L)

def scaleJ (L : ℕ → ℕ) (i k : ℕ) : ℝ :=
  let r := balanceIndex L i k
  boxJ T β Φ hμ r (r + L r)

include hc hB hA hsize hsmall hbal hscale in
theorem scaleJ_step (i k : ℕ) :
    let a := scaleJ T β Φ hμ L i
    let w := scaleWeights d L i k
    let η := scaleErrors d R c e L i k
    let D := a (k+1) - a k + η
    0 ≤ D ∧ a k ≤ 2*c*cB * Real.sqrt (w*D) + η ∧ a k ≤ 2*c*cA*w + η := by
  let r := balanceIndex L i k
  have hstep : r+3*L r ≤ (r+2*L r) + L (r+2*L r) := by
    have := hscale.1 (Nat.le_add_right r (2*L r))
    omega
  simp only [scaleJ,scaleWeights,scaleErrors,balanceIndex_succ]
  exact boxJ_recurrence T β Φ hμ e c hc hB hA hsize hsmall hbal hstep (hscale.2.1 r)

include hc hB hA hsize hsmall hbal hd hR he hscale in
theorem boxJ_criterion (i : ℕ) :
    boxJ T β Φ hμ i (i+L i) ≤ ∑' k, scaleErrors d R c e L i k := by
  have hw (k : ℕ) : 0 < scaleWeights d L i k :=
    balanceWeight_pos d _ _ hd (hR.trans (hscale.2.1 _))
  have hs := scaleJ_step T β Φ hμ e c hc hB hA hsize hsmall hbal hscale i
  refine StationaryStates.B.lemma65 (scaleJ T β Φ hμ L i) (scaleErrors d R c e L i)
    (scaleWeights d L i) (2*c*cB+1) (2*c*cA+1)
    (fun _ => boxJ_nonneg T β Φ hμ c hsize hsmall (Nat.le_add_right _ _))
    (fun _ => balanceEta_nonneg e c he hc _ _ _ _) hw
    (by positivity) (by positivity) (hscale.2.2.2.1 i) (hscale.2.2.1 i)
    (fun k => (hs k).1) (fun k => (hs k).2.1.trans ?_) (fun k => (hs k).2.2.trans ?_)
  · exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (hw k).le) le_rfl

end StationaryStates.Common
