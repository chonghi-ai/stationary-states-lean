import StationaryStates.Batch07

/-! Frequency multipliers for the finite-box coefficients. The gap is the
row energy minus the column energy. -/
noncomputable section
namespace StationaryStates.Common

def fHat (β κ ν : ℝ) : ℝ := Real.exp (-(ν ^ 2) / (2 * κ ^ 2) - β * ν / 4)

def wHat (ν : ℝ) : ℝ := Real.exp (-(ν ^ 2) / 2)

def kHat (β ν : ℝ) : ℝ := wHat ν / (1 + Real.exp (β * ν / 2))

def jumpMultiplier (β κ s ν : ℝ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ) * (ν : ℂ)) * (fHat β κ ν : ℂ)

/-- Reversing the gap conjugates the time phase. The remaining ratio is
the Gibbs square-root weight. -/
theorem jumpMultiplier_balance (β κ s ν : ℝ) :
    jumpMultiplier β κ s ν =
      (Real.exp (-β * ν / 2) : ℂ) * star (jumpMultiplier β κ s (-ν)) := by
  have hf : fHat β κ ν = Real.exp (-β * ν / 2) * fHat β κ (-ν) := by
    unfold fHat
    rw [← Real.exp_add, neg_sq]
    congr 1
    ring
  unfold jumpMultiplier
  rw [hf, Complex.ofReal_mul, Complex.star_def, map_mul, ← Complex.exp_conj,
    map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_mul Complex.I, neg_mul_neg, mul_left_comm]

theorem kHat_balance (β ν : ℝ) :
    kHat β ν = Real.exp (-β * ν / 2) * kHat β (-ν) := by
  have he : Real.exp (-β * ν / 2) * Real.exp (β * ν / 2) = 1 := by
    rw [← Real.exp_add, show -β * ν / 2 + β * ν / 2 = 0 by ring, Real.exp_zero]
  have hw : wHat (-ν) = wHat ν := by rw [wHat, neg_sq, wHat]
  unfold kHat
  rw [hw, mul_neg, ← neg_mul, ← mul_div_assoc]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_comm (Real.exp (-β * ν / 2)) (wHat ν), mul_assoc,
    mul_add (Real.exp (-β * ν / 2)), mul_one, he,
    add_comm (Real.exp (-β * ν / 2)) 1]

theorem kHat_add_reverse (β ν : ℝ) : kHat β ν + kHat β (-ν) = wHat ν := by
  rw [kHat_balance β (-ν), neg_neg, neg_mul_neg, ← one_add_mul, kHat]
  exact mul_div_cancel₀ _ (by positivity)

end StationaryStates.Common
