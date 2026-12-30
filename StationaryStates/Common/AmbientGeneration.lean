import StationaryStates.Common.QuasiFormula

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {α : Type}
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)

theorem ambient_region_generated (S : Subalgebra ℂ (QuasiLocal d q))
    (hS : ∀ x : Fin d → ℤ, ∀ A, regionToAmbient (quasiInclusion d q) {x} A ∈ S) :
    ∀ Y : Finset (Fin d → ℤ), ∀ A, regionToAmbient (quasiInclusion d q) Y A ∈ S := by
  intro Y
  induction Y using Finset.induction_on with
  | empty =>
    intro A
    let i : Config (∅ : Finset (Fin d → ℤ)) q := fun _ => 0
    have hu (j : Config (∅ : Finset (Fin d → ℤ)) q) : j = i := by
      funext z
      exact False.elim (Finset.notMem_empty _ z.property)
    have he : A = A i i • (1 : LocalObs (∅ : Finset (Fin d → ℤ)) q) := by
      ext j k
      rw [hu j,hu k,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    rw [he,map_smul,map_one]
    exact S.smul_mem S.one_mem _
  | @insert x Y hx ih =>
    intro A
    have h : ({x} : Finset (Fin d → ℤ)) ⊆ insert x Y :=
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have g := Finset.subset_insert x Y
    have he : Y = insert x Y \ ({x} : Finset (Fin d → ℤ)) := by
      rw [Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self x)]
      exact (Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hx)).symm
    rw [Matrix.matrix_eq_sum_single A,map_sum]
    refine S.sum_mem fun i _ => ?_
    rw [map_sum]
    refine S.sum_mem fun j _ => ?_
    rw [single_region_split h g he q i j,map_mul,
      regionToAmbient_comp (quasiInclusion d q) quasiInclusion_comp h,regionToAmbient_comp (quasiInclusion d q) quasiInclusion_comp g]
    exact S.mul_mem (hS x _) (ih _)

include hgen in
theorem ambientSpin_generates (D : StarSubalgebra ℂ (QuasiLocal d q))
    (hD : ∀ x a, ambientSpin F x a ∈ closure (D : Set (QuasiLocal d q))) :
    Dense (D : Set (QuasiLocal d q)) := by
  let S := D.topologicalClosure.toSubalgebra
  have hS (x : Fin d → ℤ) (A : LocalObs {x} q) : regionToAmbient (quasiInclusion d q) {x} A ∈ S := by
    let L := S.comap (regionToAmbient (quasiInclusion d q) {x}).toAlgHom
    have h : Algebra.adjoin ℂ (Set.range (F x)) ≤ L := by
      apply Algebra.adjoin_le
      rintro _ ⟨a,rfl⟩
      exact hD x a
    rw [hgen x] at h
    exact h (Algebra.mem_top)
  intro B
  apply closure_minimal _ isClosed_closure ((quasiInclusion_dense d q) B)
  intro C hc
  obtain ⟨n,A,rfl⟩ := Set.mem_iUnion.mp hc
  rw [← regionToAmbient_box (quasiInclusion d q) quasiInclusion_comp n A]
  exact ambient_region_generated S hS _ _

end StationaryStates.Common
