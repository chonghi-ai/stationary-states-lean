import StationaryStates.Common.BalanceBoxes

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

include hc hb h1 hl he hm hp hsize in
theorem boxResponse_inside (hN : i+l ≤ N) (hk : k ≤ i) (hx : x ∈ latticeBox d k) :
    boxEP T β Φ hμ (i+l) x + boxResponse T β Φ hμ (i+l) x ≤
      e (i+l+1-k-R) * (c * (latticeBox d N).card) := by
  have hxD : x ∈ latticeBox d (i+l) := latticeBox_mono (by omega : k ≤ i+l) hx
  let P := siteLimit (quasiInclusion d q) T x - quasiSite (quasiInclusion d q) T (latticeBox d (i+l)) x
  have hone : P 1 = 0 := by
    rw [show P 1 = _ by exact ContinuousLinearMap.sub_apply _ _ _,
      quasiSiteLocality_limit_one T hc hb h1 hl, quasiSite_one (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) T hc hb hxD h1,sub_zero]
  have hnorm : ‖P‖ ≤ e (i+l+1-k-R) :=
    (hl.2.2 _ x hxD _ (by omega : 1 ≤ i+l+1-k) (balance_inside_distance hk hx)).trans
      (hm (Nat.sub_le _ _))
  rw [boxEP_site T β Φ hμ hc hb hxD,boxResponse,add_comm,← sub_eq_add_neg,← Complex.sub_re,← map_sub]
  refine (Complex.re_le_norm _).trans ((hμ.apply_le _).trans ?_)
  exact (realOscillation_bound P hone _).trans (mul_le_mul hnorm
    (boxTest_size β Φ hμ c hp hsize hN) (realOscillation_nonneg _) (he _))

include hd he ht hp in
theorem boxJ_inside (hN : i+l ≤ N) (hr : R ≤ l) (h : NestedEntropyBound T β Φ hμ e c R) :
    boxJ T β Φ hμ i (i+l) - boxJ T β Φ hμ i N ≤
      (∑' j, shellTailTerm d N (l-R) e j) * (2 * (c * (latticeBox d N).card)) := by
  rw [boxJ,boxJ,← Finset.sum_sub_distrib]
  refine balance_inside_tail hd (by omega) hr he ht _ (by positivity) ?_
  intro k hk x hx
  have hxD : x ∈ latticeBox d (i+l) := latticeBox_mono (by omega : k ≤ i+l) hx
  have hh := h _ _ (latticeBox_mono hN) x hxD (i+l+1-k) (by omega)
    (fun y hy => balance_inside_distance hk hx y (Finset.mem_sdiff.mp hy).2)
  rw [mul_comm]
  exact sub_le_comm.mp hh

end StationaryStates.Common
