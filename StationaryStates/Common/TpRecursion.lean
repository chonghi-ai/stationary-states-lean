import StationaryStates.Common.TpWeights

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {D : Finset ToricSite} {ω ν : TpMean} {β : ℝ} {i j : TpIndex} {K : Finset TpIndex}
    {A B U : TpAlg}

theorem tpCentral_cover (hx : TpExchange β ω)
    (hp : ∀ x ∈ D, ∀ j b, ∃ i ∈ K, ∃ k ∈ K, TpPair i k (tpEdge x j b)) :
    TpCentral D (tpTilt ω β K) := by
  intro x hx' a b B
  obtain ⟨i,hi,k,hk,h⟩ := hp x hx' a b
  have hi' := Finset.mem_erase.mpr (And.intro h.1 hi : i ≠ k ∧ i ∈ K)
  let L := (K.erase k).erase i
  let U := tpEdge x a b
  have hc : Commute U (tpWeight β L) := by
    apply tpWeight_commute
    intro l hl
    exact h.2.2.2.2.2 l (Finset.mem_erase.mp hl).1
      (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
  rw [tpTilt_apply,tpTilt_apply,tpWeight_erase β hk,tpWeight_erase β hi']
  have he := hx h (B * tpWeight β L)
  rw [mul_assoc B (tpWeight β L),← hc.eq] at he
  simpa only [L,U,mul_assoc] using he

theorem tpOdd_zero (hx : TpExchange β ω) (h : TpPair i j U) (hc : Commute U A) :
    ω (A * tpS i * tpW β i * tpW β j) = 0 := by
  have h1 : U * (U * (A * tpS i)) = A * tpS i := by rw [← mul_assoc,h.2.2.1,one_mul]
  have h2 : U * (A * tpS i) * U = -(A * tpS i) := by
    rw [← mul_assoc,hc.eq,mul_assoc A U (tpS i),h.2.2.2.1,mul_neg,neg_mul]
    simp only [mul_assoc,h.2.2.1,mul_one]
  have he := hx h (U * (A * tpS i))
  rw [h2,h1,neg_mul,neg_mul,map_neg] at he
  exact neg_eq_self.mp he

/-- The defect at the fixed endpoint is carried to a fresh endpoint at cost t. -/
theorem tpDefect_step (hx : TpExchange β ω) (h : TpPair i j U) (hc : Commute U A) :
    ω (A * (tpS i * tpW β i)) =
      (tpT β : ℂ) * ω (A * tpS j * (tpS i * tpW β i)) := by
  have he := tpOdd_zero hx h hc
  have hcomm : Commute (tpS j) (tpS i * tpW β i) :=
    (tpS_commute j i).mul_right (tpW_commute β (tpS_commute j i))
  rw [mul_assoc A (tpS i),show tpW β j = 1 - (tpT β : ℂ) • tpS j from rfl,
    mul_sub,mul_one,mul_smul_comm,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  rw [mul_assoc A (tpS j),hcomm.eq,← mul_assoc A _ (tpS j)]
  exact he

def TpFreeEnd (i : TpIndex) (A : TpAlg) : Prop :=
  ∃ K : Finset TpIndex, ∀ L : Finset TpIndex, ∃ j, j ∉ K ∪ L ∧
    ∃ U : TpAlg, TpPair i j U ∧ Commute U A

theorem tpFree_step (h : TpFreeEnd i A) :
    ∃ j, ∃ U : TpAlg, TpPair i j U ∧ Commute U A ∧ TpFreeEnd i (A * tpS j) := by
  obtain ⟨K,hk⟩ := h
  obtain ⟨j,_,U,hu,hc⟩ := hk ∅
  refine ⟨j,U,hu,hc,insert j K,fun L => ?_⟩
  obtain ⟨k,hk',V,hv,hc'⟩ := hk (insert j L)
  have kn : k ∉ insert j K ∪ L := by
    simpa only [Finset.insert_union,Finset.union_insert] using hk'
  have hne : j ≠ k := fun he =>
    hk' (Finset.mem_union_right _ (he ▸ Finset.mem_insert_self j L))
  exact ⟨k,kn,V,hv,hc'.mul_right (hv.2.2.2.2.2 j hu.1.symm hne)⟩

end StationaryStates.Common
