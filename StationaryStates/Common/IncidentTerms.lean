import StationaryStates.Batch42

/-! B L719–727. Split the embedded Hamiltonian at x. Only the summands
missing x are required to commute with the single-site observable. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)

/-- Diameter bound in the lattice sup metric, expressed without a maximum. -/
def InteractionRange (R : ℕ) : Prop :=
  ∀ Z, Φ Z ≠ 0 → ∀ x ∈ Z, ∀ z ∈ Z, dist z x ≤ (R : ℝ)

/-- Interaction terms commute after embedding into the same finite algebra. -/
def InteractionCommutes : Prop :=
  ∀ (Y Z W : Finset (Fin d → ℤ)) (h : Z ⊆ Y) (g : W ⊆ Y),
    Commute (regionEmbed h q (Φ Z)) (regionEmbed g q (Φ W))

variable (Y D : Finset (Fin d → ℤ)) (x : Fin d → ℤ)

/-- Zero outside the ambient volume, so the summand is independent of D. -/
def ambientInteraction (Z : Finset (Fin d → ℤ)) : LocalObs Y q :=
  if h : Z ⊆ Y then regionEmbed h q (Φ Z) else 0

def incidentHamiltonian : LocalObs Y q :=
  ∑ Z ∈ D.powerset, if x ∈ Z then ambientInteraction Φ Y Z else 0

def remoteHamiltonian : LocalObs Y q :=
  ∑ Z ∈ D.powerset, if x ∈ Z then 0 else ambientInteraction Φ Y Z

theorem embedded_hamiltonian_split (h : D ⊆ Y) :
    regionEmbed h q (boxHamiltonian D q Φ) =
      incidentHamiltonian Φ Y D x + remoteHamiltonian Φ Y D x := by
  rw [boxHamiltonian, map_sum, incidentHamiltonian, remoteHamiltonian,
    ← Finset.sum_add_distrib, Finset.sum_subtype D.powerset
      (fun Z => (Iff.rfl : Z ∈ D.powerset ↔ Z ∈ D.powerset))]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [regionEmbed_trans, ambientInteraction,
    dif_pos ((Finset.mem_powerset.mp Z.property).trans h)]
  split <;> simp

theorem remoteHamiltonian_hermitian (hΦ : ∀ Z, (Φ Z).IsHermitian) (h : D ⊆ Y) :
    (remoteHamiltonian Φ Y D x).IsHermitian := by
  unfold remoteHamiltonian Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  by_cases hx : x ∈ Z
  · simp only [if_pos hx, Matrix.conjTranspose_zero]
  rw [if_neg hx, ambientInteraction, dif_pos ((Finset.mem_powerset.mp hZ).trans h)]
  exact (regionEmbed_hermitian _ q _ (hΦ Z)).eq

theorem incident_remote_commute (hc : InteractionCommutes Φ) (h : D ⊆ Y) :
    Commute (incidentHamiltonian Φ Y D x) (remoteHamiltonian Φ Y D x) := by
  unfold incidentHamiltonian remoteHamiltonian
  refine Commute.sum_left _ _ _ fun Z hZ => ?_
  by_cases hz : x ∈ Z
  · rw [if_pos hz, ambientInteraction, dif_pos ((Finset.mem_powerset.mp hZ).trans h)]
    refine Commute.sum_right _ _ _ fun W hW => ?_
    by_cases hw : x ∈ W
    · rw [if_pos hw]
      exact Commute.zero_right _
    rw [if_neg hw, ambientInteraction, dif_pos ((Finset.mem_powerset.mp hW).trans h)]
    exact hc Y Z W _ _
  rw [if_neg hz]
  exact Commute.zero_left _

theorem remote_site_commute (h : D ⊆ Y) (hx : x ∈ Y) (A : LocalObs {x} q) :
    Commute (remoteHamiltonian Φ Y D x)
      (regionEmbed (Finset.singleton_subset_iff.mpr hx) q A) := by
  unfold remoteHamiltonian
  refine Commute.sum_left _ _ _ fun Z hZ => ?_
  by_cases hz : x ∈ Z
  · rw [if_pos hz]
    exact Commute.zero_left _
  rw [if_neg hz, ambientInteraction, dif_pos ((Finset.mem_powerset.mp hZ).trans h)]
  exact regionEmbed_commute _ _ (Finset.disjoint_singleton_right.mpr hz) _ _

theorem incidentHamiltonian_eq_of_far {R : ℕ} (hr : InteractionRange Φ R)
    {D' : Finset (Fin d → ℤ)} (h : D ⊆ D')
    (hfar : ∀ z ∈ D' \ D, (R : ℝ) < dist z x) :
    incidentHamiltonian Φ Y D' x = incidentHamiltonian Φ Y D x := by
  unfold incidentHamiltonian
  symm
  refine Finset.sum_subset (Finset.powerset_mono.mpr h) fun Z hZ hnot => ?_
  by_cases hx : x ∈ Z
  · have hzero : Φ Z = 0 := by
      by_contra hne
      apply hnot
      refine Finset.mem_powerset.mpr fun z hz => ?_
      by_contra hn
      exact (hfar z (Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hZ hz, hn⟩)).not_ge
        (hr Z hne x hx z hz)
    rw [if_pos hx, ambientInteraction]
    split <;> simp [hzero]
  rw [if_neg hx]

end StationaryStates.Common
