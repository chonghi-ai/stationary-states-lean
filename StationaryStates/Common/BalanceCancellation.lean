import StationaryStates.Common.BalanceInterior
import StationaryStates.Common.BalanceOutside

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

include hd he ht in
theorem response_cancel (hN : i+l ≤ N) (f : (Fin d → ℤ) → ℝ) (hz : HasSum f 0)
    (a : ℝ) (ha : 0 ≤ a)
    (hf : ∀ j : ℕ, l < j → ∀ x ∈ boxShell d (i+l) j, f x ≤ e j * a) :
    -(∑ x ∈ latticeBox d (i+2*l), f x) ≤ (∑' j, shellTailTerm d N (l-R) e j) * a := by
  have htend : Tendsto (fun s : Finset (Fin d → ℤ) => (∑ x ∈ s, f x) -
      ∑ x ∈ latticeBox d (i+2*l), f x) atTop (𝓝 (-(∑ x ∈ latticeBox d (i+2*l), f x))) := by
    simpa only [zero_sub] using (show Tendsto (fun s : Finset (Fin d → ℤ) => ∑ x ∈ s, f x)
      atTop (𝓝 0) from hz).sub_const (∑ x ∈ latticeBox d (i+2*l), f x)
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop (latticeBox d (i+2*l))] with s hs'
  let g := fun x => max (f x) 0
  have hsite : ∀ j : ℕ, l < j → ∀ x ∈ boxShell d (i+l) j, g x ≤ e j * a :=
    fun j hj x hx => max_le (hf j hj x hx) (mul_nonneg (he _) ha)
  rw [← Finset.sum_sdiff_eq_sub (show latticeBox d (i+2*l) ⊆ s from hs')]
  refine le_trans ?_ ((far_partial_bound d (i+l) l hd a e g ha he
    (fun _ => le_max_right _ _) ht hsite (s \ latticeBox d (i+2*l))).trans
      (mul_le_mul_of_nonneg_right (balance_tail_mono e he ht hN) ha))
  refine Finset.sum_le_sum fun x hx => ?_
  rw [outerError,show i+l+l=i+2*l by omega,if_neg (Finset.mem_sdiff.mp hx).2]
  exact le_max_left _ _

include hc hb h1 hs hl he hm hp hd ht hsize in
theorem boxJ_cancel (hN : i+l ≤ N) (hr : R ≤ l) (hg : quasiGeneratorLimit T)
    (hst : QuasiStationary T μ) :
    boxJ T β Φ hμ i (i+l) ≤
      (∑ x ∈ balanceBoundary d i l, boxResponse T β Φ hμ (i+l) x) +
        2 * (∑' j, shellTailTerm d N (l-R) e j) * (c * (latticeBox d N).card) := by
  have hi := balance_inside_tail hd (by omega : i ≤ N) hr he ht
    (fun x => boxEP T β Φ hμ (i+l) x + boxResponse T β Φ hμ (i+l) x)
    (by positivity : 0 ≤ c * (latticeBox d N).card)
    (fun _ hk _ hx => boxResponse_inside T β Φ hμ e c hc hb h1 hl he hm hp hsize hN hk hx)
  have ho := response_cancel (R:=R) e he hd ht hN _
    (boxResponse_total T β Φ hμ hg hst (i+l)) (c * (latticeBox d N).card) (by positivity)
    (fun _ hj _ hx => boxResponse_outside T β Φ hμ e c hc hb h1 hs hl he hp hsize hN
      (by omega) hx)
  rw [Finset.sum_add_distrib] at hi
  rw [← Finset.sum_sdiff (latticeBox_mono (d:=d) (by omega : i ≤ i+2*l))] at ho
  unfold boxJ balanceBoundary
  linarith

end StationaryStates.Common
