import StationaryStates.Common.UcpChainGeometry
import StationaryStates.Common.OrbitVolume
import StationaryStates.Common.UcpRenyiStrength

/-! The two-site interactions are sums over disjoint parts of the
Hamiltonian. A two-site incidence bound controls the last bond as well. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {q : ℕ} (Φ : (Z : Finset (Fin 1 → ℤ)) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (h0 : Φ ∅ = 0) (hr : InteractionRange Φ 1)
    {S : ℝ} (hS : SiteStrength Φ S)

def chainBond (N : ℕ) (i : ℤ) : LocalObs (chainEdge i) q :=
  ∑ Z ∈ chainBondTerms N i, ambientInteraction Φ (chainEdge i) Z

include hΦ in
theorem chainBond_hermitian (N : ℕ) (i : ℤ) : (chainBond Φ N i).IsHermitian := by
  rw [Matrix.IsHermitian,chainBond,Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  rw [ambientInteraction,dif_pos (chainBondTerms_mem.mp hZ).1]
  exact (regionEmbed_hermitian _ q _ (hΦ _)).eq

include h0 hS in
theorem chainBond_norm [NeZero q] (N : ℕ) (i : ℤ) : ‖chainBond Φ N i‖ ≤ 2*S := by
  simpa only [chainBond,chainEdge_card,Nat.cast_ofNat] using
    interaction_subsum_norm Φ hS h0 _ _ (chainBondTerms_subset N i)

theorem chainBond_embed {N : ℕ} {i : ℤ} (hi : i ∈ chainStarts N) :
    regionEmbed (chainEdge_subset hi) q (chainBond Φ N i) =
      ∑ Z ∈ (latticeBox 1 N).powerset,
        if Z ∈ chainBondTerms N i then ambientInteraction Φ (latticeBox 1 N) Z else 0 := by
  have hs : chainBondTerms N i ⊆ (latticeBox 1 N).powerset :=
    (chainBondTerms_subset N i).trans (Finset.powerset_mono.mpr (chainEdge_subset hi))
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hs,chainBond,map_sum]
  refine Finset.sum_congr rfl fun Z hz => ?_
  have h := (chainBondTerms_mem.mp hz).1
  rw [ambientInteraction,dif_pos h,regionEmbed_trans,ambientInteraction,
    dif_pos (h.trans (chainEdge_subset hi))]

include h0 hr in
theorem chainBond_sum (N : ℕ) (hN : 1 ≤ N) :
    boxHamiltonian (latticeBox 1 N) q Φ =
      ∑ i : ↥(chainStarts N), regionEmbed (chainEdge_subset i.property) q (chainBond Φ N i.val) := by
  have hbox : boxHamiltonian (latticeBox 1 N) q Φ =
      ∑ Z ∈ (latticeBox 1 N).powerset, ambientInteraction Φ (latticeBox 1 N) Z := by
    rw [boxHamiltonian,Finset.sum_subtype (latticeBox 1 N).powerset
      (fun Z => (Iff.rfl : Z ∈ (latticeBox 1 N).powerset ↔ Z ∈ (latticeBox 1 N).powerset))]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [ambientInteraction,dif_pos (Finset.mem_powerset.mp Z.property)]
  trans ∑ i : ↥(chainStarts N), ∑ Z ∈ (latticeBox 1 N).powerset,
    if Z ∈ chainBondTerms N i.val then ambientInteraction Φ (latticeBox 1 N) Z else 0
  swap
  · exact Finset.sum_congr rfl fun i _ => (chainBond_embed Φ i.property).symm
  rw [hbox,Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  have hz := Finset.mem_powerset.mp hZ
  by_cases hn : Φ Z = 0
  · simp [ambientInteraction,dif_pos hz,hn]
  have hne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hn (h ▸ h0))
  obtain ⟨i,hi,he⟩ := chainBondTerms_exists hN hz hne (hr Z hn)
  rw [Finset.sum_eq_single_of_mem (⟨i,hi⟩ : ↥(chainStarts N)) (Finset.mem_univ _)]
  · exact (if_pos he).symm
  · intro j _ hj
    exact if_neg fun hj' => hj (Subtype.ext (chainBondTerms_unique j.property hi hj' he))

end StationaryStates.Common
