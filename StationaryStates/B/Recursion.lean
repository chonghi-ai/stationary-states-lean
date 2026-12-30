import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-!
# B v4, Lemma 6.5 (the recursion)

The correction uses a bound on finite error sums, as in §3.2 of the
Phase 0A–0C report. No tail-sum identity or limit exchange is required.
-/

namespace StationaryStates.B

open Finset

/-- Both inequalities of (4), written from the lower bound to the reciprocal drop.
Positivity is established before squaring and before clearing denominators. -/
theorem reciprocalStep {x y m c A : ℝ}
    (hx : 0 < x) (hm : 0 < m) (hc : 0 < c)
    (hstep : 0 ≤ y - x) (hflux : x ≤ c * Real.sqrt (m * (y - x)))
    (hcap : x ≤ A * m) :
    ((c ^ 2 + A) * m)⁻¹ ≤ (c ^ 2 * m + x)⁻¹ ∧
    (c ^ 2 * m + x)⁻¹ ≤ x⁻¹ - y⁻¹ := by
  have hy : 0 < y := hx.trans_le (sub_nonneg.mp hstep)
  have hd : 0 < c ^ 2 * m + x := add_pos (mul_pos (sq_pos_of_pos hc) hm) hx
  constructor
  · apply inv_anti₀ hd
    rw [add_mul]
    exact add_le_add le_rfl hcap
  · have hs := pow_le_pow_left₀ hx.le hflux 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hm.le hstep)] at hs
    rw [inv_sub_inv hx.ne' hy.ne', ← one_div, div_le_div_iff₀ hd (mul_pos hx hy), one_mul]
    calc
      x * y = (y - x) * x + x ^ 2 := by ring
      _ ≤ (y - x) * x + c ^ 2 * (m * (y - x)) := add_le_add le_rfl hs
      _ = (y - x) * (c ^ 2 * m + x) := by ring

/-- A finite prefix suffices. Only steps indexed by k < K are required, even
when K = 0. The constant E need only bound the error sum on this prefix. -/
theorem reciprocalPrefix (a η m : ℕ → ℝ) {c A E : ℝ} (K : ℕ)
    (hc : 0 < c) (hA : 0 < A)
    (hη : ∀ k < K, 0 ≤ η k) (hm : ∀ k < K, 0 < m k)
    (hstep : ∀ k < K, 0 ≤ a (k + 1) - a k + η k)
    (hflux : ∀ k < K, a k ≤ c * Real.sqrt (m k * (a (k + 1) - a k + η k)) + η k)
    (hcap : ∀ k < K, a k ≤ A * m k + η k)
    (hE : ∑ k ∈ range K, η k ≤ E) (hstart : E < a 0) :
    ∑ k ∈ range K, (m k)⁻¹ < (a 0 - E)⁻¹ * (c ^ 2 + A) := by
  let b (k : ℕ) := a k + (∑ j ∈ range k, η j) - E
  have hb0 : b 0 = a 0 - E := by simp [b]
  have hinc (k : ℕ) : b (k + 1) - b k = a (k + 1) - a k + η k := by
    dsimp [b]
    rw [sum_range_succ]
    ring
  have hmono (k : ℕ) (hk : k < K) : 0 ≤ b (k + 1) - b k := by
    rw [hinc]
    exact hstep k hk
  have hpos (k : ℕ) (hk : k ≤ K) : 0 < b k := by
    induction k with
    | zero =>
      rw [hb0]
      exact sub_pos.mpr hstart
    | succ j ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans_le (sub_nonneg.mp (hmono j hk))
  have hD : 0 < c ^ 2 + A := add_pos (sq_pos_of_pos hc) hA
  have hdrop (k : ℕ) (hk : k ∈ range K) :
      (m k)⁻¹ ≤ ((b k)⁻¹ - (b (k + 1))⁻¹) * (c ^ 2 + A) := by
    have hk' : k < K := mem_range.mp hk
    have hbudget : ∑ j ∈ range (k + 1), η j ≤ E :=
      (sum_le_sum_of_subset_of_nonneg (range_mono (show k + 1 ≤ K from hk'))
        (fun j hj _ => hη j (mem_range.mp hj))).trans hE
    rw [sum_range_succ] at hbudget
    have hcorr : b k ≤ a k - η k := by
      dsimp [b]
      rw [le_sub_iff_add_le, sub_add_eq_add_sub, add_assoc, sub_le_iff_le_add]
      exact add_le_add le_rfl hbudget
    have hf : b k ≤ c * Real.sqrt (m k * (b (k + 1) - b k)) := by
      rw [hinc]
      exact hcorr.trans (sub_le_iff_le_add.mpr (hflux k hk'))
    have ha : b k ≤ A * m k := hcorr.trans (sub_le_iff_le_add.mpr (hcap k hk'))
    obtain ⟨h₁, h₂⟩ := reciprocalStep (hpos k hk'.le) (hm k hk') hc (hmono k hk') hf ha
    have h := mul_le_mul_of_nonneg_right (h₁.trans h₂) hD.le
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hD.ne', mul_one] at h
  calc
    ∑ k ∈ range K, (m k)⁻¹
        ≤ ∑ k ∈ range K, ((b k)⁻¹ - (b (k + 1))⁻¹) * (c ^ 2 + A) := sum_le_sum hdrop
    _ = ((b 0)⁻¹ - (b K)⁻¹) * (c ^ 2 + A) := by
      rw [← sum_mul, sum_range_sub' (fun k => (b k)⁻¹)]
    _ < (a 0 - E)⁻¹ * (c ^ 2 + A) := by
      rw [hb0]
      exact mul_lt_mul_of_pos_right (sub_lt_self _ (inv_pos.mpr (hpos K le_rfl))) hD

/-- B v4, Lemma 6.5. Since the reciprocals are positive, nonsummability
means that their partial sums diverge to positive infinity. Nonnegativity of
a is included as in the manuscript, though the proof only needs positivity
of the corrected sequence under the contradiction hypothesis. -/
theorem lemma65 (a η m : ℕ → ℝ) (c A : ℝ)
    (_ha : ∀ k, 0 ≤ a k) (hη : ∀ k, 0 ≤ η k) (hm : ∀ k, 0 < m k)
    (hc : 0 < c) (hA : 0 < A)
    (hsum : Summable η) (hdiv : ¬ Summable (fun k => (m k)⁻¹))
    (hstep : ∀ k, 0 ≤ a (k + 1) - a k + η k)
    (hflux : ∀ k, a k ≤ c * Real.sqrt (m k * (a (k + 1) - a k + η k)) + η k)
    (hcap : ∀ k, a k ≤ A * m k + η k) :
    a 0 ≤ ∑' k, η k := by
  apply le_of_not_gt
  intro hstart
  apply hdiv
  refine summable_of_sum_range_le (c := (a 0 - ∑' k, η k)⁻¹ * (c ^ 2 + A))
    (fun k => inv_nonneg.mpr (hm k).le) (fun K => ?_)
  exact (reciprocalPrefix a η m K hc hA (fun k _ => hη k) (fun k _ => hm k)
    (fun k _ => hstep k) (fun k _ => hflux k) (fun k _ => hcap k)
    (hsum.sum_le_tsum (range K) (fun j _ => hη j)) hstart).le

open Filter

/-- The same conclusion with divergence stated as the limit of partial sums. -/
theorem lemma65_tendsto (a η m : ℕ → ℝ) (c A : ℝ)
    (ha : ∀ k, 0 ≤ a k) (hη : ∀ k, 0 ≤ η k) (hm : ∀ k, 0 < m k)
    (hc : 0 < c) (hA : 0 < A)
    (hsum : Summable η) (hdiv : Tendsto (fun K => ∑ k ∈ range K, (m k)⁻¹) atTop atTop)
    (hstep : ∀ k, 0 ≤ a (k + 1) - a k + η k)
    (hflux : ∀ k, a k ≤ c * Real.sqrt (m k * (a (k + 1) - a k + η k)) + η k)
    (hcap : ∀ k, a k ≤ A * m k + η k) :
    a 0 ≤ ∑' k, η k := by
  exact lemma65 a η m c A ha hη hm hc hA hsum
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => inv_nonneg.mpr (hm k).le)).mpr hdiv)
    hstep hflux hcap

end StationaryStates.B
