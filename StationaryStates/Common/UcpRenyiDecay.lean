import StationaryStates.Common.UcpRenyiTrace

/-! B v4 L1898–1905. Convert an order-two Rényi estimate to trace
distance with the explicit factor 2 and the halved exponential rate. -/
noncomputable section
namespace StationaryStates.Common
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem exp_one_le_three_aux : Real.exp 1 ≤ 3 := by
  have h : Real.exp (1/6) ≤ 6/5 := by
    have he := Real.add_one_le_exp (-(1/6))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at he
    convert he using 1
    norm_num
  have he := pow_le_pow_left₀ (Real.exp_pos _).le h 6
  rw [← Real.exp_nat_mul, show ((6:ℕ) : ℝ) * (1/6) = 1 by norm_num] at he
  exact he.trans (by norm_num)

theorem exp_sub_one_bound {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    Real.exp x - 1 ≤ 2*x := by
  have hv := convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ))
    hx (sub_nonneg.mpr h) (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at hv
  linarith [mul_le_mul_of_nonneg_left exp_one_le_three_aux hx]

theorem renyiTwo_trace_decay {ι : Type} [Fintype ι] [DecidableEq ι]
    (γ : Density ι) (hγ : γ.mat.PosDef) (ρ : Density ι)
    (D a t : ℝ) (h : renyiTwo γ ρ.mat ≤ Real.exp (-a*t) * D) :
    matrixTraceNorm (ρ.mat - γ.mat) ≤ 2 * Real.sqrt D * Real.exp (-a*t/2) := by
  let z := Real.exp (-a*t) * D
  have hz : 0 ≤ z := (renyiTwo_nonneg γ hγ ρ).trans h
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_right hz (Real.exp_pos _)
  have he : (2 * Real.sqrt D * Real.exp (-a*t/2))^2 = 4*z := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hD, sq (Real.exp _), ← Real.exp_add, add_halves]
    unfold z
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [he]
  rcases le_total z 1 with hl | hu
  · refine (renyiTwo_trace_bound γ hγ ρ).trans ?_
    have hb := exp_sub_one_bound (renyiTwo_nonneg γ hγ ρ) (h.trans hl)
    change renyiTwo γ ρ.mat ≤ z at h
    linarith
  · refine (pow_le_pow_left₀ (matrixTraceNorm_nonneg _) (density_trace_distance_le_two γ ρ) 2).trans ?_
    linarith

end StationaryStates.Common
