import StationaryStates.Common.TpOps

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {D : Finset ToricSite} {ω ν : TpMean} {β : ℝ} {i j : TpIndex} {K : Finset TpIndex}
    {A B U : TpAlg}

/-- Local KMS balance after removing the two endpoint energies. -/
def TpExchange (β : ℝ) (ω : TpMean) : Prop :=
  ∀ {i j : TpIndex} {U : TpAlg}, TpPair i j U → ∀ A : TpAlg,
    ω (A * U * tpW β i * tpW β j) = ω (U * A * tpW β i * tpW β j)

/-- There are defect strings away from D ending outside any finite list. -/
def TpExterior (D : Finset ToricSite) : Prop :=
  ∀ {i : TpIndex}, ¬tpSupp i ⊆ D → ∀ K : Finset TpIndex, ∃ j, j ∉ K ∧
    ∃ U : TpAlg, TpPair i j U ∧ ∀ A, tpLocal D A → Commute U A

theorem tpT_range (h : 0 < β) : 0 < tpT β ∧ tpT β < 1 := by
  unfold tpT
  have he : 1 < Real.exp (2*β) := Real.one_lt_exp_iff.mpr (by positivity)
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem tpS_norm (i : TpIndex) : ‖tpS i‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := tpS i)
  rw [tpS_star,tpS_square] at h
  have h1 := CStarRing.norm_star_mul_self (x := (1:TpAlg))
  rw [star_one,one_mul] at h1
  have : ‖(1:TpAlg)‖ ≤ 1 := by nlinarith
  nlinarith

theorem tpW_commute (β : ℝ) (h : Commute A (tpS i)) : Commute A (tpW β i) :=
  (Commute.one_right _).sub_right (h.smul_right _)

theorem tpW_pair (β : ℝ) (i j : TpIndex) : Commute (tpW β i) (tpW β j) :=
  tpW_commute β (tpW_commute β (tpS_commute j i)).symm

def tpWeight (β : ℝ) (K : Finset TpIndex) : TpAlg :=
  K.noncommProd (tpW β) (fun i _ j _ _ => tpW_pair β i j)

theorem tpWeight_empty (β : ℝ) : tpWeight β ∅ = 1 := by simp [tpWeight]

theorem tpWeight_insert (β : ℝ) (h : i ∉ K) :
    tpWeight β (insert i K) = tpW β i * tpWeight β K := by
  unfold tpWeight
  exact Finset.noncommProd_insert_of_notMem K i _ _ h

theorem tpWeight_erase (β : ℝ) (h : i ∈ K) :
    tpWeight β K = tpWeight β (K.erase i) * tpW β i := by
  unfold tpWeight
  exact (Finset.noncommProd_erase_mul K h (tpW β) _).symm

theorem tpWeight_commute (β : ℝ) (h : ∀ i ∈ K, Commute A (tpS i)) :
    Commute A (tpWeight β K) := by
  induction K using Finset.induction_on with
  | empty => rw [tpWeight_empty]; exact Commute.one_right _
  | @insert i K hi ih =>
    rw [tpWeight_insert β hi]
    exact (tpW_commute β (h i (Finset.mem_insert_self ..))).mul_right
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem tpWeight_union (β : ℝ) {L : Finset TpIndex} (h : Disjoint K L) :
    tpWeight β (K ∪ L) = tpWeight β K * tpWeight β L := by
  induction K using Finset.induction_on with
  | empty => simp [tpWeight_empty]
  | @insert i K hi ih =>
    rw [Finset.disjoint_insert_left] at h
    rw [Finset.insert_union,tpWeight_insert β (show i ∉ K ∪ L by
      simp only [Finset.mem_union,hi,h.1,or_self,not_false_eq_true]),tpWeight_insert β hi,
      ih h.2,mul_assoc]

def tpTilt (ω : TpMean) (β : ℝ) (K : Finset TpIndex) : TpMean :=
  ω.comp ((ContinuousLinearMap.mul ℂ TpAlg).flip (tpWeight β K))

theorem tpTilt_apply (ω : TpMean) (β : ℝ) (K : Finset TpIndex) (A : TpAlg) :
    tpTilt ω β K A = ω (A * tpWeight β K) := rfl

end StationaryStates.Common
