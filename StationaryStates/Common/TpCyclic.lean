import StationaryStates.Common.TpBase

/-! Cyclicity for the four Pauli generators implies cyclicity for an entire region. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {D : Finset ToricSite} {ω : TpMean}

theorem tpCentral_site (hω : TpCentral D ω) {x : ToricSite} (hx : x ∈ D)
    (A : LocalObs {x} 4) (B : TpAlg) :
    ω (B * regionToAmbient (quasiInclusion 2 4) {x} A) =
      ω (regionToAmbient (quasiInclusion 2 4) {x} A * B) := by
  let ι := regionToAmbient (quasiInclusion 2 4) {x}
  have hA : A ∈ Algebra.adjoin ℂ (Set.range (toricCouplings x)) := by
    rw [toricCouplings_generate]
    exact Algebra.mem_top
  refine Algebra.adjoin_induction (p := fun C _ => ∀ X : TpAlg, ω (X * ι C) = ω (ι C * X))
    ?_ ?_ ?_ ?_ hA B
  · rintro _ ⟨⟨j,b⟩,rfl⟩ X
    have hc := hω x hx j b X
    rw [tpEdge,toricEdge,dif_pos (Finset.mem_singleton_self x),regionEmbed_self] at hc
    exact hc
  · intro c X
    rw [show ι (algebraMap ℂ (LocalObs {x} 4) c) = algebraMap ℂ TpAlg c from ι.commutes c]
    exact congrArg ω (Algebra.commutes c X).symm
  · intro A₁ A₂ _ _ h₁ h₂ X
    rw [map_add,mul_add,add_mul,map_add,map_add,h₁,h₂]
  · intro A₁ A₂ _ _ h₁ h₂ X
    rw [map_mul ι,← mul_assoc,h₂,← mul_assoc,h₁,← mul_assoc]

/-- Induct on the region, factoring each matrix unit into two local units. -/
theorem tpCentral_region (hω : TpCentral D ω) (A : LocalObs D 4) (B : TpAlg) :
    ω (B * regionToAmbient (quasiInclusion 2 4) D A) =
      ω (regionToAmbient (quasiInclusion 2 4) D A * B) := by
  induction D using Finset.induction_on generalizing B with
  | empty =>
    let i : Config (∅ : Finset ToricSite) 4 := fun _ => 0
    have hu (j : Config (∅ : Finset ToricSite) 4) : j = i := by
      funext z
      exact False.elim (Finset.notMem_empty _ z.property)
    have he : A = A i i • (1 : LocalObs (∅ : Finset ToricSite) 4) := by
      ext j k
      rw [hu j,hu k,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    rw [he,map_smul,map_one,mul_smul_comm,mul_one,smul_mul_assoc,one_mul]
  | @insert x Y hx ih =>
    have h : ({x} : Finset ToricSite) ⊆ insert x Y :=
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have g := Finset.subset_insert x Y
    have he : Y = insert x Y \ ({x} : Finset ToricSite) := by
      rw [Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self x)]
      exact (Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hx)).symm
    have hY : TpCentral Y ω := fun y hy => hω y (g hy)
    have hs := tpCentral_site hω (Finset.mem_insert_self x Y)
    rw [Matrix.matrix_eq_sum_single A]
    simp only [map_sum,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [single_region_split h g he 4 i j,map_mul (regionToAmbient (quasiInclusion 2 4) (insert x Y)),
      regionToAmbient_comp _ quasiInclusion_comp h,regionToAmbient_comp _ quasiInclusion_comp g,
      ← mul_assoc,ih hY,← mul_assoc,hs,← mul_assoc]

theorem tpCentral_local (hω : TpCentral D ω) {A : TpAlg} (hA : tpLocal D A) (B : TpAlg) :
    ω (B * A) = ω (A * B) := by
  obtain ⟨C,rfl⟩ := hA
  exact tpCentral_region hω C B

end StationaryStates.Common
