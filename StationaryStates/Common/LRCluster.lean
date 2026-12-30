import StationaryStates.Common.IncidentTerms
import StationaryStates.Common.FiniteLiebRobinson

/-! Interaction clusters meeting a given support. The size and strength
estimates concern only the supports, independently of the ambient algebra. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {X D D' Z : Finset (Fin d → ℤ)} {R i : ℕ} {S : ℝ}

/-- Strength of all interaction terms incident on a single site, uniformly in the region. -/
def SiteStrength (S : ℝ) : Prop :=
  ∀ (D : Finset (Fin d → ℤ)) (x : Fin d → ℤ),
    ∑ Z ∈ D.powerset, (if x ∈ Z then ‖Φ Z‖ else 0) ≤ S

/-- Terms contributing to the evolution of observables supported on X. -/
def activeTerms (X D : Finset (Fin d → ℤ)) : Finset (Finset (Fin d → ℤ)) := by
  classical
  exact D.powerset.filter fun Z => Φ Z ≠ 0 ∧ (X ∩ Z).Nonempty

theorem mem_activeTerms : Z ∈ activeTerms Φ X D ↔
    Z ⊆ D ∧ Φ Z ≠ 0 ∧ (X ∩ Z).Nonempty := by
  classical
  rw [activeTerms, Finset.mem_filter, Finset.mem_powerset]

theorem activeTerms_spec (hr : InteractionRange Φ R) (hZ : Z ∈ activeTerms Φ X D) :
    Z ⊆ D ∧ Z.Nonempty ∧ (Z.card:ℝ) ≤ (2*(R:ℝ)+1)^d := by
  obtain ⟨hsub, hne, x, hx⟩ := (mem_activeTerms Φ).mp hZ
  have hxZ := (Finset.mem_inter.mp hx).2
  refine ⟨hsub, ⟨x, hxZ⟩, ?_⟩
  have hball : Z ⊆ latticeBall R x :=
    fun z hz => (mem_latticeBall R x z).mpr (hr Z hne x hxZ z hz)
  have hcard := Finset.card_le_card hball
  rw [card_latticeBall] at hcard
  exact_mod_cast hcard

theorem activeTerms_eq_of_far (hr : InteractionRange Φ R) (h : D ⊆ D') (hi : R < i)
    (hz : ∀ z ∈ D' \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) :
    activeTerms Φ X D' = activeTerms Φ X D := by
  ext W
  rw [mem_activeTerms, mem_activeTerms]
  constructor
  · rintro ⟨hw, hne, hmeet⟩
    refine ⟨?_, hne, hmeet⟩
    obtain ⟨x, hx⟩ := hmeet
    obtain ⟨hxX, hxW⟩ := Finset.mem_inter.mp hx
    intro z hzw
    by_contra hn
    have hlo := hz z (Finset.mem_sdiff.mpr ⟨hw hzw, hn⟩) x hxX
    exact (Nat.cast_lt.mpr hi).not_ge (hlo.trans (hr W hne x hxW z hzw))
  · rintro ⟨hw, hne, hmeet⟩
    exact ⟨hw.trans h, hne, hmeet⟩

theorem activeTerms_far (hr : InteractionRange Φ R) (hi : R < i)
    (hz : ∀ z ∈ D' \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) (hZ : Z ∈ activeTerms Φ X D) :
    ∀ z ∈ D' \ D, ∀ y ∈ Z, ((i-R:ℕ):ℝ) ≤ dist z y := by
  obtain ⟨_, hne, x, hx⟩ := (mem_activeTerms Φ).mp hZ
  obtain ⟨hxX, hxZ⟩ := Finset.mem_inter.mp hx
  intro z hzd y hy
  rw [Nat.cast_sub hi.le, sub_le_iff_le_add]
  exact (hz z hzd x hxX).trans ((dist_triangle z y x).trans
    (add_le_add le_rfl (hr Z hne x hxZ y hy)))

theorem activeTerms_sum (hs : SiteStrength Φ S) (X D : Finset (Fin d → ℤ)) :
    ∑ Z ∈ activeTerms Φ X D, ‖Φ Z‖ ≤ (X.card:ℝ)*S := by
  have hnonneg (W : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
      0 ≤ (if x ∈ W then ‖Φ W‖ else 0) := by split <;> simp
  calc
    _ ≤ ∑ Z ∈ activeTerms Φ X D, ∑ x ∈ X, if x ∈ Z then ‖Φ Z‖ else 0 := by
      refine Finset.sum_le_sum fun W hW => ?_
      obtain ⟨x, hx⟩ := ((mem_activeTerms Φ).mp hW).2.2
      obtain ⟨hxX, hxW⟩ := Finset.mem_inter.mp hx
      simpa only [if_pos hxW] using Finset.single_le_sum
        (fun x (_ : x ∈ X) => hnonneg W x) hxX
    _ ≤ ∑ Z ∈ D.powerset, ∑ x ∈ X, if x ∈ Z then ‖Φ Z‖ else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun W _ _ => Finset.sum_nonneg fun x _ => hnonneg W x)
      exact fun W hW => Finset.mem_powerset.mpr ((mem_activeTerms Φ).mp hW).1
    _ ≤ ∑ _x ∈ X, S := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun x _ => hs D x
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end StationaryStates.Common
