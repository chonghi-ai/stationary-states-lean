import StationaryStates.Common.IsingFinite

/-! Single-site energy change as a sum over incident bonds, with the
actual finite-volume boundary condition. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable (β κ J : ℝ) (hκ : 0 < κ)
    {Y : Finset (Fin 2 → ℤ)} {x : Fin 2 → ℤ} (hx : x ∈ Y)

open scoped Classical

def isingDelta (J : ℝ) (x : Fin 2 → ℤ) (η : (Fin 2 → ℤ) → Fin 2) : ℝ :=
  2*J*isingSign (η x) * ∑ y ∈ isingNeighbors x, isingSign (η y)

include hx in
theorem isingIncident_image :
    Y.powerset.filter (fun Z => isingBond Z ∧ x ∈ Z) =
      (isingNeighbors x ∩ Y).image (fun y => ({x,y} : Finset (Fin 2 → ℤ))) := by
  ext Z
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨h, hb, hm⟩
    obtain ⟨y,hy,rfl⟩ := isingBond_incident hb hm
    exact ⟨y, Finset.mem_inter.mpr ⟨isingNeighbors_mem.mpr hy, h (by simp)⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hn,hm⟩ := Finset.mem_inter.mp hy
    exact ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hm), ⟨x,y,isingNeighbors_mem.mp hn,rfl⟩, by simp⟩

theorem isingRead_flip (σ : Config Y 2) (y : Fin 2 → ℤ) (hne : y ≠ x) :
    isingRead (isingFlip (⟨x,hx⟩ : ↥Y) σ) y = isingRead σ y := by
  unfold isingRead
  split
  · rename_i hy
    have ht : (⟨y,hy⟩ : ↥Y) ≠ ⟨x,hx⟩ := fun he => hne (congrArg Subtype.val he)
    simp [isingFlip, ht]
  · rfl

theorem isingEnergyChange_neighbors (σ : Config Y 2) :
    isingEnergyChange J hx σ = 2*J*isingSign (isingRead σ x) *
      ∑ y ∈ isingNeighbors x ∩ Y, isingSign (isingRead σ y) := by
  let τ := isingFlip (⟨x,hx⟩ : ↥Y) σ
  let F := fun Z => isingBondEnergy J Z (isingRead τ) - isingBondEnergy J Z (isingRead σ)
  have hf : isingEnergyChange J hx σ =
      ∑ Z ∈ Y.powerset.filter (fun Z => isingBond Z ∧ x ∈ Z), F Z := by
    rw [isingEnergyChange, isingEnergy, isingEnergy, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro Z hY hZ
    rw [Finset.mem_filter] at hZ
    unfold F isingBondEnergy
    split
    · rename_i hb
      have hn : x ∉ Z := fun hm => hZ ⟨hY,hb,hm⟩
      apply sub_eq_zero.mpr
      congr 1
      refine Finset.prod_congr rfl fun y hy => ?_
      rw [show isingRead τ y = isingRead σ y from
        isingRead_flip hx σ y (fun h => hn (h ▸ hy))]
    · exact sub_self _
  have hinj : Set.InjOn (fun y => ({x,y} : Finset (Fin 2 → ℤ))) (↑(isingNeighbors x ∩ Y)) := by
    intro y hy z _ he
    have hn := (isingNeighbors_mem.mp (Finset.mem_inter.mp hy).1).ne.symm
    change ({x,y} : Finset (Fin 2 → ℤ)) = {x,z} at he
    have hm : y ∈ ({x,z} : Finset (Fin 2 → ℤ)) := by rw [← he]; simp
    simpa [hn] using hm
  rw [hf, isingIncident_image hx, Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have ha := isingNeighbors_mem.mp (Finset.mem_inter.mp hy).1
  have he : isingSign (isingRead τ x) = -isingSign (isingRead σ x) := by
    simp [τ, isingRead, hx, isingFlip, isingSign_flip]
  dsimp only [F]
  rw [isingBondEnergy_pair J _ ha, isingBondEnergy_pair J _ ha, he,
    show isingRead τ y = isingRead σ y from isingRead_flip hx σ y ha.ne.symm]
  ring

theorem isingEnergyChange_eq (hy : isingNeighbors x ⊆ Y) (σ : Config Y 2) :
    isingEnergyChange J hx σ = isingDelta J x (isingRead σ) := by
  rw [isingEnergyChange_neighbors J hx, Finset.inter_eq_left.mpr hy, isingDelta]

end StationaryStates.Common
