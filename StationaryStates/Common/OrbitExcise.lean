import StationaryStates.Common.UcpRenyiStrength

/-! Removing a finite region from a Hamiltonian deletes precisely the
nonzero interactions meeting that region, including all boundary terms. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {X D Y : Finset (Fin d → ℤ)}

theorem embedded_hamiltonian_sum (h : D ⊆ Y) :
    regionEmbed h q (boxHamiltonian D q Φ) =
      ∑ Z ∈ D.powerset, ambientInteraction Φ Y Z := by
  rw [boxHamiltonian, map_sum, Finset.sum_subtype D.powerset
    (fun Z => (Iff.rfl : Z ∈ D.powerset ↔ Z ∈ D.powerset))]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [regionEmbed_trans, ambientInteraction,
    dif_pos ((Finset.mem_powerset.mp Z.property).trans h)]

theorem excise_hamiltonian (X Y : Finset (Fin d → ℤ)) :
    boxHamiltonian Y q Φ - regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q
      (boxHamiltonian (Y \ X) q Φ) =
      ∑ Z ∈ activeTerms Φ X Y, ambientInteraction Φ Y Z := by
  classical
  have hp : (Y \ X).powerset = Y.powerset.filter (fun Z => ¬(X ∩ Z).Nonempty) := by
    ext Z
    rw [Finset.mem_powerset, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h
      exact ⟨h.trans Finset.sdiff_subset,fun ⟨_,hx⟩ =>
        (Finset.mem_sdiff.mp (h (Finset.mem_inter.mp hx).2)).2 (Finset.mem_inter.mp hx).1⟩
    · rintro ⟨hz,hm⟩ x hx
      exact Finset.mem_sdiff.mpr ⟨hz hx,fun h => hm ⟨x,Finset.mem_inter.mpr ⟨h,hx⟩⟩⟩
  have he := embedded_hamiltonian_sum Φ (Finset.Subset.refl Y)
  rw [regionEmbed_self] at he
  rw [he, embedded_hamiltonian_sum, hp, activeTerms, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  by_cases hz : Φ Z = 0
  · simp only [ambientInteraction, dif_pos (Finset.mem_powerset.mp hZ), hz, map_zero]
    simp
  by_cases hm : (X ∩ Z).Nonempty <;> simp [hz,hm]

theorem excise_norm (X Y : Finset (Fin d → ℤ)) (hq : 1 ≤ q) {S : ℝ} (hS : SiteStrength Φ S) :
    ‖boxHamiltonian Y q Φ - regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q
      (boxHamiltonian (Y \ X) q Φ)‖ ≤ (X.card : ℝ) * S := by
  rw [excise_hamiltonian]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (activeTerms_sum Φ hS X Y))
  intro Z hZ
  rw [ambientInteraction, dif_pos ((mem_activeTerms Φ).mp hZ).1, regionEmbed_norm _ hq]

end StationaryStates.Common
