import StationaryStates.Common.TpBase

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {D W : Finset ToricSite} {A B : TpAlg}

theorem tpLocal_mono (h : D ⊆ W) (ha : tpLocal D A) : tpLocal W A := by
  obtain ⟨a,rfl⟩ := ha
  exact ⟨regionEmbed h 4 a,regionToAmbient_comp _ quasiInclusion_comp h a⟩

theorem tpLocal_mul (ha : tpLocal D A) (hb : tpLocal D B) : tpLocal D (A*B) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  exact ⟨a*b,map_mul _ _ _⟩

theorem tpLocal_one (D : Finset ToricSite) : tpLocal D 1 := ⟨1,map_one _⟩

theorem tpS_in {i : TpIndex} (h : tpSupp i ⊆ D) :
    tpS i = regionToAmbient (quasiInclusion 2 4) D (toricWord D i.1 i.2) := by
  rw [tpS,← regionToAmbient_comp _ quasiInclusion_comp h,
    toricWord_embed h (show toricSupport i.1 i.2 ⊆ tpSupp i from Finset.Subset.refl _)]

theorem tpS_commute (i j : TpIndex) : Commute (tpS i) (tpS j) := by
  have h : tpSupp i ⊆ tpSupp i ∪ tpSupp j := Finset.subset_union_left
  have g : tpSupp j ⊆ tpSupp i ∪ tpSupp j := Finset.subset_union_right
  rw [tpS_in h,tpS_in g]
  exact (toricWord_commute h g).map _

theorem tpS_square (i : TpIndex) : tpS i * tpS i = 1 := by
  rw [tpS,← map_mul,(toricWord_involution ..).2,map_one]

theorem tpS_star (i : TpIndex) : star (tpS i) = tpS i := by
  rw [tpS,← map_star,(toricWord_involution ..).1]

end StationaryStates.Common
