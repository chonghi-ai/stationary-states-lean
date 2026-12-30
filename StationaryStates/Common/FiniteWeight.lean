import StationaryStates.Batch28

/-! The finite-support scalar weight from B L713–714. -/
noncomputable section
namespace StationaryStates.Common

def cutoffWeight (R : ℕ) (M₀ : ℝ) (j : ℕ) : ℝ :=
  if j ≤ R then 2 * M₀ else 0

theorem cutoffWeight_nonneg (R : ℕ) (M₀ : ℝ) (hM : 0 ≤ M₀) (j : ℕ) :
    0 ≤ cutoffWeight R M₀ j := by
  unfold cutoffWeight
  split
  · exact mul_nonneg (by norm_num) hM
  · exact le_rfl

theorem cutoffWeight_antitone (R : ℕ) (M₀ : ℝ) (hM : 0 ≤ M₀) :
    Antitone (cutoffWeight R M₀) := by
  intro i j hij
  by_cases hj : j ≤ R
  · simp only [cutoffWeight, if_pos hj, if_pos (hij.trans hj), le_refl]
  · rw [show cutoffWeight R M₀ j = 0 from if_neg hj]
    exact cutoffWeight_nonneg R M₀ hM i

theorem cutoffWeight_moment (d R : ℕ) (M₀ : ℝ) :
    Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * cutoffWeight R M₀ j else 0) := by
  apply summable_of_ne_finset_zero (s := Finset.Iic R)
  intro j hj
  rw [Finset.mem_Iic] at hj
  simp [cutoffWeight, hj]

theorem cutoff_far_tail (d N m R : ℕ) (hd : 1 ≤ d) (M₀ a : ℝ) (f : (Fin d → ℤ) → ℝ)
    (hM : 0 ≤ M₀) (ha : 0 ≤ a) (hf : ∀ y, 0 ≤ f y)
    (hsite : ∀ j : ℕ, m < j → ∀ y ∈ boxShell d N j, f y ≤ cutoffWeight R M₀ j * a) :
    Summable (shellTailTerm d N m (cutoffWeight R M₀)) ∧ Summable (outerError d N m f) ∧
    (∑' y, outerError d N m f y) ≤ (∑' j, shellTailTerm d N m (cutoffWeight R M₀) j) * a :=
  far_tail_bound d N m hd a (cutoffWeight R M₀) f ha (cutoffWeight_nonneg R M₀ hM) hf
    (cutoffWeight_moment d R M₀) hsite

/-- At and beyond the cutoff, both tails have sum zero. -/
theorem cutoff_far_tail_zero (d N m R : ℕ) (hd : 1 ≤ d) (hRm : R ≤ m)
    (M₀ a : ℝ) (f : (Fin d → ℤ) → ℝ)
    (hM : 0 ≤ M₀) (ha : 0 ≤ a) (hf : ∀ y, 0 ≤ f y)
    (hsite : ∀ j : ℕ, m < j → ∀ y ∈ boxShell d N j, f y ≤ cutoffWeight R M₀ j * a) :
    HasSum (shellTailTerm d N m (cutoffWeight R M₀)) 0 ∧ HasSum (outerError d N m f) 0 := by
  have hzero : HasSum (shellTailTerm d N m (cutoffWeight R M₀)) 0 := by
    refine hasSum_zero.congr_fun ?_
    intro j
    by_cases hj : m < j
    · simp [shellTailTerm, hj, cutoffWeight, not_le.mpr (hRm.trans_lt hj)]
    · exact if_neg hj
  obtain ⟨_, hs, hub⟩ := cutoff_far_tail d N m R hd M₀ a f hM ha hf hsite
  rw [hzero.tsum_eq, zero_mul] at hub
  exact ⟨hzero, hs.hasSum_iff.mpr (le_antisymm hub (tsum_nonneg (outerError_nonneg d N m f hf)))⟩

end StationaryStates.Common
