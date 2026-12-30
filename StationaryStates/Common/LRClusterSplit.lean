import StationaryStates.Common.LRCluster

/-! The part of the Hamiltonian not in the active cluster commutes with
the initial observable, without a commutation hypothesis on the interaction. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {X D Y : Finset (Fin d → ℤ)}

theorem activeTerms_hermitian (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (X D Y : Finset (Fin d → ℤ)) :
    (∑ Z ∈ activeTerms Φ X D, ambientInteraction Φ Y Z).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  unfold ambientInteraction
  split
  · exact (regionEmbed_hermitian _ q _ (hΦ Z)).eq
  exact Matrix.conjTranspose_zero

theorem activeTerms_commute (h : D ⊆ Y) (hx : X ⊆ Y) (A : LocalObs X q) :
    Commute (regionEmbed h q (boxHamiltonian D q Φ) -
      ∑ Z ∈ activeTerms Φ X D, ambientInteraction Φ Y Z)
      (regionEmbed hx q A) := by
  classical
  have he : regionEmbed h q (boxHamiltonian D q Φ) =
      ∑ Z ∈ D.powerset, ambientInteraction Φ Y Z := by
    rw [boxHamiltonian, map_sum, Finset.sum_subtype D.powerset
      (fun Z => (Iff.rfl : Z ∈ D.powerset ↔ Z ∈ D.powerset))]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [regionEmbed_trans, ambientInteraction,
      dif_pos ((Finset.mem_powerset.mp Z.property).trans h)]
  rw [he, activeTerms, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Commute.sum_left _ _ _ fun Z hZ => ?_
  split
  · rw [sub_self]
    exact Commute.zero_left _
  next hn =>
    rw [sub_zero, ambientInteraction, dif_pos ((Finset.mem_powerset.mp hZ).trans h)]
    by_cases h0 : Φ Z = 0
    · rw [h0, map_zero]
      exact Commute.zero_left _
    have hd : Disjoint Z X := Finset.disjoint_left.mpr fun z hz hx' =>
      hn ⟨h0, z, Finset.mem_inter.mpr ⟨hx', hz⟩⟩
    exact regionEmbed_commute _ _ hd _ _

theorem activeTerms_commute_self (hx : X ⊆ Y) (A : LocalObs X q) :
    Commute (boxHamiltonian Y q Φ - ∑ Z ∈ activeTerms Φ X Y, ambientInteraction Φ Y Z)
      (regionEmbed hx q A) := by
  have hc := activeTerms_commute Φ (Finset.Subset.refl Y) hx A
  rw [regionEmbed_self] at hc
  exact hc

end StationaryStates.Common
