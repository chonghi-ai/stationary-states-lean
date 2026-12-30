import StationaryStates.Common.TailCover
import StationaryStates.Common.TailMoment

/-! Scalar tails in A L921, L937 and B L1536. The only summability input
is the positive-index moment. No choice of an ordering of the lattice is needed. -/
namespace StationaryStates.Common

theorem far_partial_bound (d N m : ℕ) (hd : 1 ≤ d) (a : ℝ) (e : ℕ → ℝ) (f : (Fin d → ℤ) → ℝ)
    (ha : 0 ≤ a) (he : ∀ j, 0 ≤ e j) (hf : ∀ y, 0 ≤ f y)
    (hs : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hsite : ∀ j : ℕ, m < j → ∀ y ∈ boxShell d N j, f y ≤ e j * a)
    (s : Finset (Fin d → ℤ)) :
    ∑ y ∈ s, outerError d N m f y ≤ (∑' j, shellTailTerm d N m e j) * a := by
  obtain ⟨H, hmH, hsub⟩ := finite_latticeBox_cover N m s
  have hfinite := (far_weighted_sum d N m H hd hmH a e f ha he hf
    (fun j hj => hsite j (Finset.mem_Ioc.mp hj).1)).2
  have hD := shellTailTerm_summable d N m e he hs
  refine ((outerError_sum_le N m H f hf s hsub).trans hfinite).trans ?_
  apply mul_le_mul_of_nonneg_right _ ha
  refine le_trans ?_ (hD.sum_le_tsum (Finset.Ioc m H)
    (fun j _ => shellTailTerm_nonneg d N m e he j))
  refine Finset.sum_le_sum fun j hj => ?_
  rw [shellTailTerm, if_pos (Finset.mem_Ioc.mp hj).1]

/-- Both series converge. The bound is obtained from *all* finite subsums. -/
theorem far_tail_bound (d N m : ℕ) (hd : 1 ≤ d) (a : ℝ) (e : ℕ → ℝ) (f : (Fin d → ℤ) → ℝ)
    (ha : 0 ≤ a) (he : ∀ j, 0 ≤ e j) (hf : ∀ y, 0 ≤ f y)
    (hs : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hsite : ∀ j : ℕ, m < j → ∀ y ∈ boxShell d N j, f y ≤ e j * a) :
    Summable (shellTailTerm d N m e) ∧ Summable (outerError d N m f) ∧
    (∑' y, outerError d N m f y) ≤ (∑' j, shellTailTerm d N m e j) * a := by
  have hfinite := far_partial_bound d N m hd a e f ha he hf hs hsite
  have hout : Summable (outerError d N m f) :=
    summable_of_sum_le (outerError_nonneg d N m f hf) hfinite
  exact ⟨shellTailTerm_summable d N m e he hs, hout, hout.tsum_le_of_sum_le hfinite⟩

end StationaryStates.Common
