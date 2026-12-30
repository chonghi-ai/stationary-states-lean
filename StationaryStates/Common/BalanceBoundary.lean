import StationaryStates.Common.BalanceCancellation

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
    {i l n N k : ℕ} {M : ℝ} (hc : SystemCompatible T) (hb : SystemBound T M)
    (h1 : SystemKillsOne T) (hs : SystemSupport T) (hl : quasiSiteLocality T e)
    (he : ∀ j, 0 ≤ e j) (hm : Antitone e) (hp : 0 ≤ c) (hd : 1 ≤ d)
    (ht : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1) * e j else 0))
    (hsize : EntropySize β Φ hμ c)
    {cB cA : ℝ}

include hp he in
theorem balanceEta_nonneg (R i l N : ℕ) : 0 ≤ balanceEta d R c e i l N := by
  unfold balanceEta
  exact mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg (by norm_num) (tsum_nonneg (shellTailTerm_nonneg _ _ _ _ he)))
      (mul_nonneg (by positivity) (he _)))

include he hp in
theorem balance_response_sum (hN : i+3*l ≤ N)
    (h : LayerBounds T β Φ hμ e c cB cA)
    (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ x ∈ balanceBoundary d i l,
      min (cB * layerM d l c * Real.sqrt (boxEP T β Φ hμ N x)) (cA * layerM d l c) ≤ f x) :
    ∑ x ∈ balanceBoundary d i l, boxResponse T β Φ hμ (i+l) x ≤
      (∑ x ∈ balanceBoundary d i l, f x) +
        (balanceBoundary d i l).card * (3 * e (l+1) * c * (latticeBox d N).card) := by
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => (h _ _ _ hN x hx).trans ?_
  exact add_le_add (hf x hx) (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card (latticeBox_mono (by omega))))
    (mul_nonneg (mul_nonneg (by norm_num) (he _)) hp))

end StationaryStates.Common
