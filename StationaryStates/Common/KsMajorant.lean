import StationaryStates.Common.KsForward

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {J M : ℝ} {r : ℝ → ℝ} {μ : SpinMeasure} {v w : ℝ → SpinMeasure}
  (hv : KsForward J r μ v) (hw : KsForward J r μ w)
  (hm : 0 < M) (hr : ∀ x η, |r (isingDelta J x η)| ≤ M)

include hm hr in
theorem ksRhs_bound {k n : ℕ} {s : ℝ} (hs : 0 ≤ s) {p q : SpinMeasure}
    (ih : ∀ (Z : Finset (Fin 2 → ℤ)) (g : Config Z 2 → ℂ), Z.card ≤ 9*(k+1+1) →
      ‖ksAverage p Z g - ksAverage q Z g‖ ≤ 2*‖g‖*((k+1+n).choose n:ℝ)*(18*M)^n*s^n)
    (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) (hy : Y.card ≤ 9*(k+1)) :
    ‖ksRhs J r Y f p - ksRhs J r Y f q‖ ≤
      2*‖f‖*((k+(n+1)).choose (n+1):ℝ)*(18*M)^(n+1)*(((n:ℝ)+1)*s^n) := by
  let B := 2*(2*M*‖f‖)*((k+1+n).choose n:ℝ)*(18*M)^n*s^n
  unfold ksRhs
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B ?_).trans ?_)
  · intro x _
    refine (ih (ksPatch Y x) (ksUpdate J r Y f x) (by have := ksPatch_card Y x; omega)).trans ?_
    have hf := ksUpdate_bound J r Y f hm hr x
    unfold B
    gcongr
  · rw [nsmul_eq_mul]
    have hc : (Y.card:ℝ) ≤ 9*((k:ℝ)+1) := by exact_mod_cast hy
    refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ B by unfold B; positivity)).trans ?_
    unfold B
    rw [pow_succ (18*M)]
    have h := ksChoose_step k n
    exact le_of_eq (by
      linear_combination 36 * ‖f‖ * M * (18*M)^n * s^n * h)

include hv hw hm hr in
theorem ksTaylor_bound {a : ℝ} (ha : 0 ≤ a) (he : v a = w a) (n : ℕ) :
    ∀ (k : ℕ) (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ), Y.card ≤ 9*(k+1) →
      ∀ t, a ≤ t → ‖ksAverage (v t) Y f - ksAverage (w t) Y f‖ ≤
        2*‖f‖*((k+n).choose n:ℝ)*(18*M)^n*(t-a)^n := by
  induction n with
  | zero =>
    intro k Y f _ t _
    simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    exact (norm_sub_le _ _).trans ((add_le_add (ksAverage_bound Y f (v t))
      (ksAverage_bound Y f (w t))).trans (le_of_eq (by ring)))
  | succ n ih =>
    intro k Y f hy t ht
    let C := 2*‖f‖*((k+(n+1)).choose (n+1):ℝ)*(18*M)^(n+1)
    have hd (s : ℝ) : HasDerivAt (fun u => C*(u-a)^(n+1)) (C*(((n:ℝ)+1)*(s-a)^n)) s := by
      simpa using ((((hasDerivAt_id' s).sub_const a).pow (n+1)).const_mul C)
    have sub : Set.Icc a t ⊆ Set.Ici (0:ℝ) := fun _ h => ha.trans h.1
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun s => ksRhs J r Y f (v s) - ksRhs J r Y f (w s))
      (((hv.2 Y f).1.mono sub).sub ((hw.2 Y f).1.mono sub)) (fun s h =>
        ((hv.2 Y f).2 s (ha.trans h.1)).sub ((hw.2 Y f).2 s (ha.trans h.1)))
      (by simp [he]) hd (fun s h => ?_) (Set.right_mem_Icc.mpr ht)
    exact ksRhs_bound hm hr (k := k) (n := n) (sub_nonneg.mpr h.1)
      (fun Z g hz => ih (k+1) Z g hz s h.1) Y f hy

end StationaryStates.Common
