import StationaryStates.Common.LRCluster

/-! The finite interaction norm at the origin bounds every finite-volume
incidence sum. No thermodynamic limit or choice of a larger volume is needed. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {R : ℕ} {U : ℝ}

theorem siteStrength_ball_le (hr : InteractionRange Φ R)
    (D : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    (∑ Z ∈ D.powerset, if x ∈ Z then ‖Φ Z‖ else 0) ≤
      ∑ Z ∈ (latticeBall R x).powerset, if x ∈ Z then ‖Φ Z‖ else 0 := by
  let B := (latticeBall R x).powerset
  let F := fun Z => if x ∈ Z then ‖Φ Z‖ else (0:ℝ)
  calc
    _ = ∑ Z ∈ D.powerset ∩ B, F Z := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun Z hZ hn => ?_
      dsimp only [F]
      by_cases hx : x ∈ Z
      · rw [if_pos hx]
        have hz : Φ Z = 0 := by
          by_contra hne
          exact hn (Finset.mem_inter.mpr ⟨hZ, Finset.mem_powerset.mpr fun y hy =>
            (mem_latticeBall R x y).mpr (hr Z hne x hx y hy)⟩)
        rw [hz, norm_zero]
      rw [if_neg hx]
    _ ≤ ∑ Z ∈ B, F Z := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun Z _ _ => ?_
      dsimp only [F]
      split <;> simp

theorem siteStrength_uniform (hr : InteractionRange Φ R)
    (hu : 0 ≤ U) (hU : ∀ Z, ‖Φ Z‖ ≤ U) :
    SiteStrength Φ ((2:ℝ)^((2*R+1)^d)*U) := by
  intro D x
  refine (siteStrength_ball_le Φ hr D x).trans ?_
  calc
    _ ≤ ∑ _Z ∈ (latticeBall R x).powerset, U :=
      Finset.sum_le_sum fun Z _ => by split <;> first | exact hU Z | exact hu
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, card_latticeBall,
        Nat.cast_pow, Nat.cast_ofNat]

theorem siteStrength_translate (hr : InteractionRange Φ R)
    (htr : ∀ (Z : Finset (Fin d → ℤ)) (x : Fin d → ℤ),
      ‖Φ Z‖ = ‖Φ (Z.image (fun y => y - x))‖) :
    SiteStrength Φ (∑ Z ∈ (latticeBall R (0 : Fin d → ℤ)).powerset,
      if (0 : Fin d → ℤ) ∈ Z then ‖Φ Z‖ else 0) := by
  intro D x
  refine (siteStrength_ball_le Φ hr D x).trans ?_
  let shift := fun y : Fin d → ℤ => y - x
  let P := (latticeBall R x).powerset
  let F := fun Z => if (0 : Fin d → ℤ) ∈ Z then ‖Φ Z‖ else (0:ℝ)
  have hinj : Set.InjOn shift (latticeBall R x) :=
    fun _ _ _ _ h => sub_left_inj.mp h
  have him : P.image (·.image shift) ⊆ (latticeBall R (0 : Fin d → ℤ)).powerset := by
    intro Z hZ
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hZ
    refine Finset.mem_powerset.mpr fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hdist := (mem_latticeBall R x z).mp (Finset.mem_powerset.mp hW hz)
    apply (mem_latticeBall R 0 _).mpr
    simpa only [sub_self, shift] using (dist_sub_right z x x).le.trans hdist
  calc
    _ = ∑ Z ∈ P.image (·.image shift), F Z := by
      rw [Finset.sum_image (Finset.image_injOn_powerset_of_injOn hinj)]
      refine Finset.sum_congr rfl fun Z _ => ?_
      have hz : (0 : Fin d → ℤ) ∈ Z.image shift ↔ x ∈ Z := by
        simp only [Finset.mem_image, shift, sub_eq_zero, exists_eq_right]
      dsimp only [F]
      rw [if_congr hz (htr Z x).symm rfl]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg him fun Z _ _ => ?_
      dsimp only [F]
      split <;> simp

theorem exists_siteStrength_translate (hr : InteractionRange Φ R)
    (htr : ∀ (Z : Finset (Fin d → ℤ)) (x : Fin d → ℤ),
      ‖Φ Z‖ = ‖Φ (Z.image (fun y => y - x))‖) :
    ∃ S, 0 ≤ S ∧ SiteStrength Φ S := by
  refine ⟨_, ?_, siteStrength_translate Φ hr htr⟩
  exact Finset.sum_nonneg fun Z _ => by split <;> simp

end StationaryStates.Common
