import StationaryStates.Common.UcpLrCommutator

/-! B v4 Appendix A, L2200 and L2229–2232. Absolute summability
of the actual lattice exponential, and translation of its total mass. -/
noncomputable section
namespace StationaryStates.Common

def lrC3 (d : ℕ) (μ : ℝ) : ℝ :=
  ∑' y : Fin d → ℤ, Real.exp (-(μ/2) * dist y 0)

variable {d : ℕ} {μ : ℝ}

theorem lrWeight_summable (hd : 1 ≤ d) (hμ : 0 < μ) :
    Summable (fun y : Fin d → ℤ => Real.exp (-μ * dist y 0)) := by
  let e := fun j : ℕ => Real.exp (-μ * j)
  let f := fun y : Fin d → ℤ => Real.exp (-μ * dist y 0)
  have hp (j : ℕ) : 0 ≤ e j := (Real.exp_pos _).le
  have he : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1) * e j else 0) := by
    have hs : Summable (fun j : ℕ => (j:ℝ)^(d-1) * Real.exp (-μ * j)) :=
      Real.summable_pow_mul_exp_neg_nat_mul (d-1) hμ
    exact Summable.of_nonneg_of_le (fun _ => by unfold e; split <;> positivity)
      (fun _ => by unfold e; split <;> first | exact le_rfl | positivity) hs
  have hsite (j : ℕ) (hj : 0 < j) (y : Fin d → ℤ) (hy : y ∈ boxShell d 0 j) :
      f y ≤ e j * 1 := by
    have h := ((mem_boxShell_iff_distance 0 j hj y).mp hy).1 0 (center_in_ball _ _)
    rw [mul_one]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hμ.le))
  have hs := (far_tail_bound d 0 0 hd 1 e f zero_le_one hp
    (fun _ => (Real.exp_pos _).le) he hsite).2.1
  apply Summable.of_norm_bounded_eventually hs
  filter_upwards [(latticeBox d (0+0)).finite_toSet.compl_mem_cofinite] with y hy
  change y ∉ latticeBox d (0+0) at hy
  rw [outerError, if_neg hy, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem lrC3_ge_one (hd : 1 ≤ d) (hμ : 0 < μ) : 1 ≤ lrC3 d μ := by
  have hs := lrWeight_summable hd (half_pos hμ)
  simpa only [dist_self, mul_zero, Real.exp_zero] using
    hs.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)

theorem lrWeight_translate_bound (hd : 1 ≤ d) (hμ : 0 < μ)
    (x : Fin d → ℤ) (Y : Finset (Fin d → ℤ)) :
    (∑ y ∈ Y, Real.exp (-(μ/2) * dist x y)) ≤ lrC3 d μ := by
  let f := fun y : Fin d → ℤ => Real.exp (-(μ/2) * dist y 0)
  have hs : Summable f := lrWeight_summable hd (half_pos hμ)
  let e := Equiv.subLeft x
  have he (y : Fin d → ℤ) : Real.exp (-(μ/2) * dist x y) = f (e y) := by
    unfold f
    change _ = Real.exp (-(μ/2) * dist (x-y) 0)
    rw [dist_zero_right, dist_eq_norm]
  simp_rw [he]
  rw [← Finset.sum_image (e.injective.injOn)]
  exact hs.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)

theorem lrDoubleSum_far (hd : 1 ≤ d) (hμ : 0 < μ)
    (X Y : Finset (Fin d → ℤ)) (r : ℝ) (h : ∀ y ∈ Y, ∀ x ∈ X, r ≤ dist y x) :
    lrDoubleSum μ X Y ≤ (X.card : ℝ) * (lrC3 d μ * Real.exp (-(μ/2)*r)) := by
  refine (Finset.sum_le_card_nsmul X _ _ ?_).trans_eq (nsmul_eq_mul _ _)
  intro x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lrWeight_translate_bound hd hμ x Y)
    (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hz := h y hy x hx
  rw [dist_comm] at hz
  linarith only [mul_le_mul_of_nonneg_left hz hμ.le]

end StationaryStates.Common
