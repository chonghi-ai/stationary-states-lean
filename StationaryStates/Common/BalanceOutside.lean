import StationaryStates.Common.SiteLimitGenerator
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

include hc hb h1 hs hl he hp hsize in
theorem boxResponse_outside (hN : n ≤ N) (hj : 1 ≤ j) (hx : x ∈ boxShell d n j) :
    boxResponse T β Φ hμ n x ≤ e j * (c * (latticeBox d N).card) := by
  have hu := ((quasiSiteFar_of_locality T hc hb hs h1 hl _ x _ hj
    ((mem_boxShell_iff_distance n j hj x).mp hx).1 (layerTest β Φ (hμ.density _))).2).2
  refine (Complex.re_le_norm _).trans ((hμ.apply_le _).trans ?_)
  exact hu.trans (mul_le_mul_of_nonneg_left (boxTest_size β Φ hμ c hp hsize hN) (he _))

theorem boxResponse_total (hg : quasiGeneratorLimit T) (hst : QuasiStationary T μ) (n : ℕ) :
    HasSum (boxResponse T β Φ hμ n) 0 := by
  have ht := μ.hasSum (hg (latticeBox d n) (layerTest β Φ (hμ.density _))).2.1
  rw [hst.2] at ht
  exact Complex.reCLM.hasSum ht

include he ht in
theorem balance_tail_mono (hn : n ≤ N) :
    (∑' j, shellTailTerm d n l e j) ≤ ∑' j, shellTailTerm d N (l-R) e j := by
  apply (shellTailTerm_summable d n l e he ht).tsum_le_tsum _
    (shellTailTerm_summable d N (l-R) e he ht)
  intro j
  by_cases hj : l < j
  · rw [shellTailTerm,if_pos hj,shellTailTerm,if_pos (by omega : l-R < j)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by positivity)) (he _)
  · rw [shellTailTerm,if_neg hj]
    exact shellTailTerm_nonneg _ _ _ _ he _

end StationaryStates.Common
