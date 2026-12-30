import StationaryStates.Batch52

/-! Open-chain geometry in B, proof of Theorem 2.9(i). The singleton
at the right endpoint is assigned to the last bond. -/
noncomputable section
namespace StationaryStates.Common

def chainPoint (i : ℤ) : Fin 1 → ℤ := fun _ => i

def chainStarts (N : ℕ) := Finset.Ico (-(N : ℤ)) (N : ℤ)

def chainEdge (i : ℤ) : Finset (Fin 1 → ℤ) := {chainPoint i,chainPoint (i+1)}

def chainBondTerms (N : ℕ) (i : ℤ) : Finset (Finset (Fin 1 → ℤ)) :=
  (chainEdge i).powerset.filter fun Z =>
    chainPoint i ∈ Z ∨ (i+1 = (N:ℤ) ∧ chainPoint (i+1) ∈ Z)

variable {N : ℕ} {i j : ℤ} {x : Fin 1 → ℤ} {Z : Finset (Fin 1 → ℤ)}

theorem chainPoint_eq_iff : x = chainPoint i ↔ x 0 = i := by
  refine ⟨fun h => h ▸ rfl,fun h => ?_⟩
  funext a
  rw [Subsingleton.elim a 0]
  exact h

theorem chainEdge_mem : x ∈ chainEdge i ↔ x 0 = i ∨ x 0 = i+1 := by
  simp only [chainEdge,Finset.mem_insert,Finset.mem_singleton,chainPoint_eq_iff]

theorem chainEdge_card (i : ℤ) : (chainEdge i).card = 2 := by
  have h : chainPoint i ≠ chainPoint (i+1) := by
    rw [Ne,chainPoint_eq_iff,chainPoint]
    omega
  simp [chainEdge,h]

theorem chain_box_mem : x ∈ latticeBox 1 N ↔ -(N:ℤ) ≤ x 0 ∧ x 0 ≤ (N:ℤ) := by
  simp only [latticeBox,mem_latticeBall_iff_coord,Pi.zero_apply,zero_sub,zero_add]
  exact ⟨fun h => h 0,fun h a => (Subsingleton.elim (0 : Fin 1) a) ▸ h⟩

theorem chainEdge_subset (hi : i ∈ chainStarts N) : chainEdge i ⊆ latticeBox 1 N := by
  rw [chainStarts,Finset.mem_Ico] at hi
  intro x hx
  rw [chain_box_mem]
  rw [chainEdge_mem] at hx
  omega

theorem chainBondTerms_mem :
    Z ∈ chainBondTerms N i ↔ Z ⊆ chainEdge i ∧
    (chainPoint i ∈ Z ∨ (i+1 = (N:ℤ) ∧ chainPoint (i+1) ∈ Z)) := by
  rw [chainBondTerms,Finset.mem_filter,Finset.mem_powerset]

theorem chainBondTerms_subset (N : ℕ) (i : ℤ) :
    chainBondTerms N i ⊆ (chainEdge i).powerset := Finset.filter_subset _ _

theorem chainBondTerms_le (hi : Z ∈ chainBondTerms N i) (hj : Z ∈ chainBondTerms N j)
    (hj' : j ∈ chainStarts N) : j ≤ i := by
  rcases (chainBondTerms_mem.mp hi).2 with h|⟨h,_⟩
  · have hs := chainEdge_mem.mp ((chainBondTerms_mem.mp hj).1 h)
    simp only [chainPoint] at hs
    omega
  · rw [chainStarts,Finset.mem_Ico] at hj'
    omega

theorem chainBondTerms_unique (hi : i ∈ chainStarts N) (hj : j ∈ chainStarts N)
    (h : Z ∈ chainBondTerms N i) (g : Z ∈ chainBondTerms N j) : i = j :=
  le_antisymm (chainBondTerms_le g h hi) (chainBondTerms_le h g hj)

theorem chainBondTerms_exists (hN : 1 ≤ N) (hZ : Z ⊆ latticeBox 1 N) (hne : Z.Nonempty)
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, dist y x ≤ (↑(1:ℕ) : ℝ)) :
    ∃ i ∈ chainStarts N, Z ∈ chainBondTerms N i := by
  obtain ⟨x,hx,hmin⟩ := Z.exists_min_image (fun x => x 0) hne
  have hx' := chain_box_mem.mp (hZ hx)
  by_cases h : x 0 < (N:ℤ)
  · refine ⟨x 0,Finset.mem_Ico.mpr ⟨hx'.1,h⟩,chainBondTerms_mem.mpr
      ⟨?_,Or.inl ((chainPoint_eq_iff.mpr (rfl : x 0 = x 0)) ▸ hx)⟩⟩
    intro y hy
    have hl : x 0 ≤ y 0 := hmin y hy
    have hu := (mem_latticeBall_iff_coord 1 x y).mp
      ((mem_latticeBall 1 x y).mpr (hdiam x hx y hy)) 0
    rw [chainEdge_mem]
    omega
  · have he : x 0 = (N:ℤ)-1+1 := by omega
    refine ⟨(N:ℤ)-1,Finset.mem_Ico.mpr (by omega),chainBondTerms_mem.mpr
      ⟨?_,Or.inr ⟨by omega,(chainPoint_eq_iff.mpr he) ▸ hx⟩⟩⟩
    intro y hy
    have hl : x 0 ≤ y 0 := hmin y hy
    have hu := chain_box_mem.mp (hZ hy)
    rw [chainEdge_mem]
    omega

end StationaryStates.Common
