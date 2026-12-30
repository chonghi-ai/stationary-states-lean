import StationaryStates.Common.UcpLayerStatement
import StationaryStates.Common.UcpSurprisalLift

/-! Scalar estimates for the layer. Keeping the square root intact covers
the one-dimensional factor and the empty intersection as well. -/
noncomputable section
namespace StationaryStates.Common
open Real

theorem layerM_nonneg (d ℓ : ℕ) {c₁ : ℝ} (hc : 0 ≤ c₁) : 0 ≤ layerM d ℓ c₁ := by
  unfold layerM
  positivity

theorem layer_surprisal_sqrt (r : ℝ) (hr : 1 ≤ r) :
    Real.sqrt (surprisalConstant r) ≤ 2*Real.log r + 2 := by
  have hx := Real.log_nonneg hr
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h1 : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : 1 + exp 1 ≤ exp (3/2) := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,exp_add]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/2)) (exp_pos 1).le]
  have h3 : log (r^2 + exp 1) ≤ 2 * log r + 3/2 := by
    rw [Real.log_le_iff_le_exp (by positivity),exp_add,two_mul (log r),exp_add,
      Real.exp_log hp,← sq r]
    have h4 := one_le_pow₀ hr (n := 2)
    linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg r),
      mul_le_mul_of_nonneg_right h4 (exp_pos 1).le]
  have h4 : 4 / exp 1 ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have h5 : 0 ≤ log (r^2 + exp 1) := log_nonneg (by nlinarith)
  rw [surprisalConstant,Real.sqrt_le_iff]
  exact ⟨by linarith,by nlinarith [pow_le_pow_left₀ h5 h3 2]⟩

theorem layer_surprisal_bound {q d ℓ n : ℕ} [NeZero q] {β S c₁ : ℝ}
    (hβ : 0 ≤ β) (hs : 0 ≤ S) (hc : gibbsVolumeRate q β S + 1 ≤ c₁)
    (hn : n ≤ (2*ℓ+1)^d) :
    Real.sqrt (surprisalConstant ((q:ℝ)^n)) + 2 * β * ((2*(ℓ:ℝ)+1)^d * S) ≤ layerM d ℓ c₁ := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q : 1 ≤ q)
  have hl := layer_surprisal_sqrt _ (one_le_pow₀ hq (n := n))
  rw [Real.log_pow] at hl
  have hv : (1:ℝ) ≤ (2*(ℓ:ℝ)+1)^d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
  have hn' : (n:ℝ) ≤ (2*(ℓ:ℝ)+1)^d := by exact_mod_cast hn
  unfold layerM
  unfold gibbsVolumeRate at hc
  linarith only [hl,hv,mul_le_mul_of_nonneg_right hn' (log_nonneg hq),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2*(ℓ:ℝ)+1)^d),
    mul_nonneg (mul_nonneg hβ hs) (by positivity : 0 ≤ (2*(ℓ:ℝ)+1)^d)]

end StationaryStates.Common
