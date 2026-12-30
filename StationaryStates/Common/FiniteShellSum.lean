import StationaryStates.Batch38

/-! B L1560–1562 in a finite outer box. Only sites in S need shell estimates. -/
namespace StationaryStates.Common

theorem finite_shell_sum (d N m : ℕ) (hd : 1 ≤ d) (S : Finset (Fin d → ℤ))
    (a K c : ℝ) (ha : 0 ≤ a) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ)
    (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j))
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hsite : ∀ j : ℕ, m < j → ∀ y ∈ S ∩ boxShell d N j, f y ≤ e j * a) :
    Summable (shellTailTerm d N m e) ∧
    (∑ y ∈ S \ latticeBox d (N+m), f y) ≤ shellD2 d N m e * a := by
  have hs := decay_moment d K c hK hc e he hb
  refine ⟨shellTailTerm_summable d N m e he hs, ?_⟩
  let g := fun y => if y ∈ S then f y else 0
  have hg (y) : 0 ≤ g y := by
    unfold g
    split
    · exact hf y
    · exact le_rfl
  have hbound (j : ℕ) (hj : m < j) (y) (hy : y ∈ boxShell d N j) : g y ≤ e j * a := by
    by_cases h : y ∈ S
    · rw [show g y = f y from if_pos h]
      exact hsite j hj y (Finset.mem_inter.mpr ⟨h, hy⟩)
    · rw [show g y = 0 from if_neg h]
      exact mul_nonneg (he j) ha
  refine le_trans ?_ (far_partial_bound d N m hd a e g ha he hg hs hbound
    (S \ latticeBox d (N+m)))
  refine le_of_eq (Finset.sum_congr rfl fun y hy => ?_)
  obtain ⟨hyS, hyZ⟩ := Finset.mem_sdiff.mp hy
  rw [outerError, if_neg hyZ, show g y = f y from if_pos hyS]

end StationaryStates.Common
