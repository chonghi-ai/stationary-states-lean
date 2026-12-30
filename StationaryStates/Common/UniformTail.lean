import StationaryStates.Common.ShellReindex
import StationaryStates.Common.ShellComparison

/-! A common constant for every radius, cutoff and admissible scalar weight. -/
noncomputable section
namespace StationaryStates.Common

def shellD2 (d N m : ℕ) (e : ℕ → ℝ) : ℝ :=
  ∑' j, shellTailTerm d N m e j

theorem tail_factor_le (d N m : ℕ) (hm : m ≤ N) (H c : ℝ) (hH : 0 ≤ H) :
    H * (2 * ((N : ℝ) + m) + 3)^(d-1) * (1 + (m : ℝ))^d * Real.exp (-c * m) ≤
    H * (4 * (N : ℝ) + 3)^(d-1) * (1 + (N : ℝ))^d * Real.exp (-c * m) := by
  have h : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hr : 2 * ((N : ℝ) + m) + 3 ≤ 4 * (N : ℝ) + 3 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) hH)
    (pow_le_pow_left₀ (by positivity) (add_le_add_right h (1 : ℝ)) _) (by positivity) (by positivity)

theorem uniform_tail_bound (d : ℕ) (hd : 1 ≤ d) (K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    ∃ H : ℝ, 0 < H ∧ ∀ (N m : ℕ) (e : ℕ → ℝ), (∀ j, 0 ≤ e j) →
      (∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) →
      Summable (shellTailTerm d N m e) ∧ 0 ≤ shellD2 d N m e ∧
      shellD2 d N m e ≤ H * (2 * ((N : ℝ) + m) + 3)^(d-1) * (1 + (m : ℝ))^d * Real.exp (-c * m) ∧
      (m ≤ N → shellD2 d N m e ≤ H * (4 * (N : ℝ) + 3)^(d-1) * (1 + (N : ℝ))^d *
        Real.exp (-c * m)) := by
  let g : ℕ → ℝ := fun h => (1 + (h : ℝ))^((d-1)+d) * Real.exp (-c * h)
  have hg : Summable g := shifted_exp_summable ((d-1)+d) c hc
  have hgpos : 0 < ∑' h, g h :=
    hg.tsum_pos (fun h => by unfold g; positivity) 0 (by unfold g; positivity)
  let H := 2 * (d : ℝ) * K * ∑' h, g h
  have hH : 0 < H := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
    unfold H
    positivity
  refine ⟨H, hH, ?_⟩
  intro N m e he hb
  let P := 2 * (d : ℝ) * K * (2 * ((N : ℝ) + m) + 3)^(d-1) * (1 + (m : ℝ))^d * Real.exp (-c * m)
  have hle : ∀ h : ℕ, shellTailTerm d N m e (m+h) ≤ P * g h :=
    shifted_shell_le d N m K c hK e he hb
  have hs : Summable (fun h : ℕ => shellTailTerm d N m e (m+h)) :=
    Summable.of_nonneg_of_le (fun h => shellTailTerm_nonneg d N m e he (m+h)) hle (hg.mul_left P)
  obtain ⟨hsum, heq⟩ := shell_tail_reindex d N m e hs
  have hub : shellD2 d N m e ≤
      H * (2 * ((N : ℝ) + m) + 3)^(d-1) * (1 + (m : ℝ))^d * Real.exp (-c * m) := by
    rw [shellD2, heq]
    refine (hs.tsum_le_tsum hle (hg.mul_left P)).trans_eq ?_
    rw [hg.tsum_mul_left]
    unfold P H
    ring
  exact ⟨hsum, tsum_nonneg (shellTailTerm_nonneg d N m e he), hub,
    fun hm => hub.trans (tail_factor_le d N m hm H c hH.le)⟩

end StationaryStates.Common
