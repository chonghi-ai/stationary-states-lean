import StationaryStates.Common.BalanceHarmonic

/-! A telescoping majorant for signed errors. It supplies the
quantitative 1/(i+1) bound together with absolute convergence. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

def balanceTailFactor (K : ℝ) (i k : ℕ) :=
  K/(((k+i:ℕ):ℝ)+1) - K/(((k+1+i:ℕ):ℝ)+1)

theorem balanceTailFactor_lower (K : ℝ) (hK : 0 ≤ K) (i k : ℕ) :
    K / (((k+i:ℕ):ℝ)+2)^2 ≤ balanceTailFactor K i k := by
  rw [balanceTailFactor, show k+1+i=k+i+1 by omega, Nat.cast_add (k+i), Nat.cast_one,
    show ((k+i:ℕ):ℝ)+1+1 = ((k+i:ℕ):ℝ)+2 by ring]
  field_simp
  nlinarith

theorem balanceTail_tendsto (K : ℝ) :
    Tendsto (fun i : ℕ => K / ((i:ℝ)+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem balanceTailFactor_sum (K : ℝ) (hK : 0 ≤ K) (i : ℕ) :
    HasSum (balanceTailFactor K i) (K / ((i:ℝ)+1)) := by
  have hp (k) : 0 ≤ balanceTailFactor K i k :=
    (show 0 ≤ K / (((k+i:ℕ):ℝ)+2)^2 by positivity).trans (balanceTailFactor_lower K hK i k)
  apply (hasSum_iff_tendsto_nat_of_nonneg hp _).mpr
  let f := fun k : ℕ => K / (((k+i:ℕ):ℝ)+1)
  have ht : Tendsto f atTop (𝓝 0) := (balanceTail_tendsto K).comp
    (tendsto_add_atTop_nat i)
  have he (n) : (∑ k ∈ Finset.range n, balanceTailFactor K i k) = K / ((i:ℝ)+1) - f n := by
    change (∑ k ∈ Finset.range n, (f k - f (k+1))) = _
    rw [Finset.sum_range_sub']
    simp [f]
  simp_rw [he]
  simpa only [sub_zero] using (tendsto_const_nhds (x := K / ((i:ℝ)+1))).sub ht

theorem balanceTail_control (f : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (i : ℕ)
    (h : ∀ k : ℕ, |f k| ≤ K / (((k+i:ℕ):ℝ)+2)^2) :
    Summable f ∧ |∑' k, f k| ≤ K / ((i:ℝ)+1) := by
  have hb (k) : ‖f k‖ ≤ balanceTailFactor K i k := by
    rw [Real.norm_eq_abs]
    exact (h k).trans (balanceTailFactor_lower K hK i k)
  have hp := balanceTailFactor_sum K hK i
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg (f k)) hb hp.summable
  refine ⟨hs.of_norm, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb hp.summable).trans_eq hp.tsum_eq)

end StationaryStates.Common
