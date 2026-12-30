import StationaryStates.Batch20

/-! Split the finite family by intersection with X, as in A L867–869. -/
noncomputable section
namespace StationaryStates.Common

variable {Ω ι : Type} [DecidableEq Ω] {Y : Finset Ω} {q : ℕ}
variable (I : Finset ι) (D : ι → Finset Ω) (T : ι → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
variable (X : Finset Ω)

def nearSum : LocalObs Y q →ₗ[ℂ] LocalObs Y q :=
  ∑ i ∈ I with ¬ Disjoint X (D i), T i

theorem nearSum_apply (A : LocalObs Y q) :
    nearSum I D T X A = ∑ i ∈ I with ¬ Disjoint X (D i), T i A := by
  rw [nearSum, LinearMap.sum_apply]

theorem sum_far_near :
    (∑ i ∈ I, T i) = farSum I D T X + nearSum I D T X :=
  (Finset.sum_filter_add_sum_filter_not I (fun i => Disjoint X (D i)) T).symm

theorem farSum_all (hd : ∀ i ∈ I, Disjoint X (D i)) :
    farSum I D T X = ∑ i ∈ I, T i := by
  rw [farSum, Finset.filter_eq_self.mpr hd]

theorem nearSum_empty (hd : ∀ i ∈ I, Disjoint X (D i)) :
    nearSum I D T X = 0 := by
  have he := sum_far_near I D T X
  rw [farSum_all I D T X hd] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

theorem nearSum_all (hn : ∀ i ∈ I, ¬ Disjoint X (D i)) :
    nearSum I D T X = ∑ i ∈ I, T i := by
  rw [nearSum, Finset.filter_eq_self.mpr hn]

end StationaryStates.Common
