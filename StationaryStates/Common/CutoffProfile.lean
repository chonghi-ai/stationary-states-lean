import StationaryStates.Batch42

/-! Finite-range locality on the whole common outer matrix algebra. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def cutoffProfile (R : ℕ) (M : ℝ) (i : ℕ) : ℝ := if i ≤ R then 2*M else 0

theorem cutoffProfile_antitone {M : ℝ} (R : ℕ) (hM : 0 ≤ M) :
    Antitone (cutoffProfile R M) := by
  intro i j h
  unfold cutoffProfile
  split_ifs <;> first | exact le_rfl | omega | positivity

theorem cutoffProfile_nonneg {M : ℝ} (R : ℕ) (hM : 0 ≤ M) (j : ℕ) :
    0 ≤ cutoffProfile R M j := by
  unfold cutoffProfile
  split <;> positivity

theorem cutoffProfile_decay {M : ℝ} (d R : ℕ) (hM : 0 ≤ M) (j : ℕ) :
    cutoffProfile R M j ≤ 2*M*Real.exp R * (1 + (j:ℝ))^d * Real.exp (-1 * j) := by
  unfold cutoffProfile
  split
  next hj =>
    have he : 1 ≤ Real.exp (R + -1 * (j:ℝ)) :=
      Real.one_le_exp_iff.mpr (by linarith [show (j:ℝ) ≤ R by exact_mod_cast hj])
    have hp : 1 ≤ (1 + (j:ℝ))^d := one_le_pow₀ (by simp)
    calc
      _ ≤ 2*M*((1 + (j:ℝ))^d * Real.exp (R + -1 * (j:ℝ))) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hp he)
      _ = _ := by rw [Real.exp_add]; ring
  next => positivity

theorem cutoffProfile_locality {d q : ℕ} (T : FiniteSystem d q) {M : ℝ}
    (ht : SystemBound T M) (R : ℕ)
    (hfar : ∀ {Y D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ}, D ⊆ D' → D' ⊆ Y →
      x ∈ D → (∀ z ∈ D' \ D, (R : ℝ) < dist z x) → T Y D' x = T Y D x) :
    SystemLocality T (cutoffProfile R M) := by
  intro Y D D' h g x hx i _ hz
  unfold cutoffProfile
  split
  next =>
    change ‖(T Y D' x).toContinuousLinearMap - (T Y D x).toContinuousLinearMap‖ ≤ _
    exact (norm_sub_le (T Y D' x).toContinuousLinearMap (T Y D x).toContinuousLinearMap).trans ((add_le_add (ht Y D' g x (h hx))
      (ht Y D (h.trans g) x hx)).trans_eq (two_mul M).symm)
  next hR =>
    rw [hfar h g hx (fun z hz' => lt_of_lt_of_le (by exact_mod_cast Nat.lt_of_not_ge hR)
      (hz z hz')), sub_self]
    change ‖(0 : LocalObs Y q →L[ℂ] LocalObs Y q)‖ ≤ 0
    exact le_of_eq (@norm_zero (LocalObs Y q →L[ℂ] LocalObs Y q) _)

end StationaryStates.Common
