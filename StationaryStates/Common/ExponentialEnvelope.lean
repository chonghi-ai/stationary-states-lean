import StationaryStates.Common.ShiftedDecay

/-! The actual real supremum over the discrete tail in A L553–557 and B L729–735. -/
noncomputable section
namespace StationaryStates.Common

def decayProfile (d : ℕ) (C c : ℝ) (j : ℕ) : ℝ :=
  C * (1 + (j : ℝ))^d * Real.exp (-c * j)

def expEnvelope (d : ℕ) (C c θ : ℝ) (ℓ : ℕ) : ℝ :=
  max 1 θ * sSup (decayProfile d C c '' Set.Ici ℓ)

theorem decay_tail_nonempty (d : ℕ) (C c : ℝ) (ℓ : ℕ) :
    (decayProfile d C c '' Set.Ici ℓ).Nonempty :=
  ⟨decayProfile d C c ℓ, ℓ, Set.mem_Ici.mpr le_rfl, rfl⟩

/-- A single constant works for every starting point. -/
theorem decay_tail_control (d : ℕ) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ ℓ : ℕ, ∀ z ∈ decayProfile d C c '' Set.Ici ℓ,
      z ≤ B * decayProfile d C c ℓ := by
  obtain ⟨B, hB, hbound⟩ := shifted_exp_uniform d c hc
  refine ⟨B, hB, ?_⟩
  rintro ℓ _ ⟨j, hj, rfl⟩
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (Set.mem_Ici.mp hj)
  have hpoly : 1 + ((ℓ+h : ℕ) : ℝ) ≤ (1 + (ℓ : ℝ)) * (1 + (h : ℝ)) := by
    rw [Nat.cast_add]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) (Nat.cast_nonneg (α := ℝ) h)]
  calc
    decayProfile d C c (ℓ+h) ≤
        C * ((1 + (ℓ : ℝ)) * (1 + (h : ℝ)))^d * Real.exp (-c * ↑(ℓ+h)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpoly d) hC.le)
        (Real.exp_pos _).le
    _ = ((1 + (h : ℝ))^d * Real.exp (-c * h)) * decayProfile d C c ℓ := by
      rw [Nat.cast_add, mul_add (-c), Real.exp_add, mul_pow, decayProfile]
      ring
    _ ≤ B * decayProfile d C c ℓ :=
      mul_le_mul_of_nonneg_right (hbound h) (by unfold decayProfile; positivity)

theorem decay_tail_bddAbove (d : ℕ) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (ℓ : ℕ) :
    BddAbove (decayProfile d C c '' Set.Ici ℓ) := by
  obtain ⟨B, _, hb⟩ := decay_tail_control d C c hC hc
  exact ⟨B * decayProfile d C c ℓ, fun _ hz => hb ℓ _ hz⟩

theorem expEnvelope_antitone (d : ℕ) (C c θ : ℝ) (hC : 0 < C) (hc : 0 < c) :
    Antitone (expEnvelope d C c θ) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (csSup_le_csSup (decay_tail_bddAbove d C c hC hc i) (decay_tail_nonempty d C c j)
      (Set.image_mono (Set.Ici_subset_Ici.mpr hij)))
    (zero_le_one.trans (le_max_left 1 θ))

theorem expEnvelope_dominates (d : ℕ) (C c θ : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hθ : 0 ≤ θ) (ℓ : ℕ) :
    decayProfile d C c ℓ ≤ expEnvelope d C c θ ℓ ∧
    θ * decayProfile d C c ℓ ≤ expEnvelope d C c θ ℓ := by
  have hraw : 0 ≤ decayProfile d C c ℓ := by unfold decayProfile; positivity
  have hs : decayProfile d C c ℓ ≤ sSup (decayProfile d C c '' Set.Ici ℓ) :=
    le_csSup (decay_tail_bddAbove d C c hC hc ℓ) ⟨ℓ, Set.mem_Ici.mpr le_rfl, rfl⟩
  exact ⟨hs.trans (le_mul_of_one_le_left (hraw.trans hs) (le_max_left 1 θ)),
    (mul_le_mul_of_nonneg_left hs hθ).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 θ) (hraw.trans hs))⟩

theorem expEnvelope_nonneg (d : ℕ) (C c θ : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hθ : 0 ≤ θ) (ℓ : ℕ) : 0 ≤ expEnvelope d C c θ ℓ := by
  refine le_trans ?_ (expEnvelope_dominates d C c θ hC hc hθ ℓ).1
  unfold decayProfile
  positivity

theorem expEnvelope_bound (d : ℕ) (C c θ : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℕ,
      expEnvelope d C c θ ℓ ≤ K * (1 + (ℓ : ℝ))^d * Real.exp (-c * ℓ) := by
  obtain ⟨B, hB, hb⟩ := decay_tail_control d C c hC hc
  have hm : 0 < max 1 θ := zero_lt_one.trans_le (le_max_left 1 θ)
  refine ⟨max 1 θ * B * C, by positivity, ?_⟩
  intro ℓ
  refine (mul_le_mul_of_nonneg_left
    (csSup_le (decay_tail_nonempty d C c ℓ) (hb ℓ)) hm.le).trans_eq ?_
  unfold decayProfile
  ring

end StationaryStates.Common
