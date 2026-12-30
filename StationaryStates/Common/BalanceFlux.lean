import StationaryStates.Common.BalanceBoundary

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
    {cB cA : ℝ} (hg : quasiGeneratorLimit T) (hst : QuasiStationary T μ)
    (hnest : NestedEntropyBound T β Φ hμ e c R) (hlay : LayerBounds T β Φ hμ e c cB cA)

def BoxBalance (R : ℕ) (cB cA : ℝ) : Prop :=
  ∀ (i l N : ℕ), i+3*l ≤ N → R ≤ l →
    let η := balanceEta d R c e i l N
    let J := boxJ T β Φ hμ i (i+l)
    let B := balanceBoundary d i l
    J ≤ cB * layerM d l c * (∑ x ∈ B, Real.sqrt (boxEP T β Φ hμ N x)) + η ∧
    J ≤ cA * layerM d l c * B.card + η ∧
    J - η ≤ boxJ T β Φ hμ i N

include hc hb h1 hs hl he hm hp hd ht hsize hg hst hlay in
theorem boxJ_flux (hN : i+3*l ≤ N) (hr : R ≤ l)
    (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ x ∈ balanceBoundary d i l,
      min (cB * layerM d l c * Real.sqrt (boxEP T β Φ hμ N x)) (cA * layerM d l c) ≤ f x) :
    boxJ T β Φ hμ i (i+l) ≤
      (∑ x ∈ balanceBoundary d i l, f x) + balanceEta d R c e i l N := by
  refine (boxJ_cancel T β Φ hμ e c hc hb h1 hs hl he hm hp hd ht hsize
    (by omega : i+l ≤ N) hr hg hst).trans ?_
  refine (add_le_add (balance_response_sum T β Φ hμ e c he hp hN hlay f hf) le_rfl).trans_eq ?_
  unfold balanceEta
  ring

include hc hb h1 hs hl he hm hp hd ht hsize hg hst hnest hlay in
theorem lemmaB64 : BoxBalance T β Φ hμ e c R cB cA := by
  intro i l N hN hr η J B
  have hu := boxJ_flux T β Φ hμ e c hc hb h1 hs hl he hm hp hd ht hsize hg hst hlay hN hr
  refine ⟨?_,?_,sub_le_comm.mp ?_⟩
  · rw [Finset.mul_sum]
    exact hu _ (fun _ _ => min_le_left _ _)
  · simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (↑(balanceBoundary d i l).card : ℝ)]
      using hu (fun _ => cA * layerM d l c) (fun _ _ => min_le_right _ _)
  · refine (boxJ_inside T β Φ hμ e c he hp hd ht (by omega : i+l ≤ N) hr hnest).trans ?_
    unfold η balanceEta
    rw [mul_add]
    exact le_add_of_le_of_nonneg (by apply le_of_eq;ring) (mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (he _)))

end StationaryStates.Common
