import StationaryStates.Batch52

/-! A set of diameter at most R in the integer supremum metric fits
inside a product of intervals with R+1 lattice sites in each coordinate. -/
noncomputable section
namespace StationaryStates.Common

variable {d R : ℕ} {Z : Finset (Fin d → ℤ)}

theorem lrDiameter_card (h : ∀ x ∈ Z, ∀ y ∈ Z, dist y x ≤ (R : ℝ)) :
    Z.card ≤ (R+1)^d := by
  rcases Z.eq_empty_or_nonempty with he | hn
  · simp [he]
  choose w hw hmin using fun i : Fin d => Finset.exists_min_image Z (fun x => x i) hn
  let P := fun i : Fin d => Finset.Icc (w i i) (w i i + (R:ℤ))
  have hs : Z ⊆ Fintype.piFinset P := by
    intro y hy
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨hmin i y hy, ?_⟩
    have hi := h (w i) (hw i) y hy
    exact ((mem_latticeBall_iff_coord R (w i) y).mp ((mem_latticeBall R (w i) y).mpr hi) i).2
  have hc (i : Fin d) : (P i).card = R+1 := by
    unfold P
    rw [Int.card_Icc]
    omega
  refine (Finset.card_le_card hs).trans_eq ?_
  rw [Fintype.card_piFinset]
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem lrWeight_diameter {μ : ℝ} (hμ : 0 < μ) (x y : Fin d → ℤ)
    (hd : ∀ z ∈ Z, dist z y ≤ (R : ℝ)) (hc : Z.card ≤ (R+1)^d) :
    ∑ z ∈ Z, Real.exp (-μ * dist x z) ≤
      ((R : ℝ) + 1)^d * Real.exp (μ * R) * Real.exp (-μ * dist x y) := by
  have he (z : Fin d → ℤ) (hz : z ∈ Z) :
      Real.exp (-μ * dist x z) ≤ Real.exp (μ * R) * Real.exp (-μ * dist x y) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have ht := (dist_triangle x z y).trans (add_le_add le_rfl (hd z hz))
    linarith only [mul_le_mul_of_nonneg_left ht hμ.le]
  have hcr : (Z.card : ℝ) ≤ ((R : ℝ) + 1)^d := by exact_mod_cast hc
  refine (Finset.sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul, mul_assoc (((R : ℝ)+1)^d)]
  exact mul_le_mul_of_nonneg_right hcr (by positivity)

end StationaryStates.Common
