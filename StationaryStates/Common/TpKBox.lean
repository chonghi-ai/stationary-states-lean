import StationaryStates.Common.TpOps

/-! Embed the finite Hamiltonian term by term before taking commutators. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def tpKTerm (Y : Finset ToricSite) : TpAlg :=
  regionToAmbient (quasiInclusion 2 4) Y (toricInteraction Y)

def tpKH (D : Finset ToricSite) : TpAlg :=
  ∑ Y ∈ D.powerset, tpKTerm Y

theorem tpKH_eq (D : Finset ToricSite) :
    regionToAmbient (quasiInclusion 2 4) D (boxHamiltonian D 4 toricInteraction) = tpKH D := by
  rw [boxHamiltonian, map_sum, tpKH,
    Finset.sum_subtype D.powerset (fun Y => (Iff.rfl : Y ∈ D.powerset ↔ Y ∈ D.powerset))]
  refine Finset.sum_congr rfl fun Y _ => ?_
  exact regionToAmbient_comp _ quasiInclusion_comp _ _

theorem tpKTerm_support (k : TpIndex) : tpKTerm (tpSupp k) = -tpS k := by
  rw [tpKTerm, toricInteraction_term (show toricSupport k.1 k.2 = tpSupp k from rfl),
    map_neg, tpS]

theorem tpKTerm_zero {Y : Finset ToricSite} (hY : ¬ ToricShape Y) :
    tpKTerm Y = 0 := by
  rw [tpKTerm, toricInteraction_other hY, map_zero]

theorem tpKH_commute (D : Finset ToricSite) (i : TpIndex) :
    Commute (tpS i) (tpKH D) := by
  refine Commute.sum_right _ _ _ fun Y _ => ?_
  by_cases hY : ToricShape Y
  · change ∃ k, tpSupp k = Y at hY
    obtain ⟨k, rfl⟩ := hY
    rw [tpKTerm_support]
    exact (tpS_commute i k).neg_right
  · rw [tpKTerm_zero hY]
    exact Commute.zero_right _

variable {i j : TpIndex} {U : TpAlg}

theorem tpKTerm_delta (hp : TpPair i j U) (Y : Finset ToricSite) :
    tpKTerm Y * U - U * tpKTerm Y =
      (if Y = tpSupp i then (2 : ℂ) • (U * tpS i) else 0) +
      (if Y = tpSupp j then (2 : ℂ) • (U * tpS j) else 0) := by
  have hn : tpSupp i ≠ tpSupp j := fun he => hp.1 (toricSupport_injective he)
  by_cases hi : Y = tpSupp i
  · subst Y
    rw [if_pos rfl, if_neg hn, tpKTerm_support, neg_mul, mul_neg, ← hp.2.2.2.1, two_smul]
    abel
  rw [if_neg hi, zero_add]
  by_cases hj : Y = tpSupp j
  · subst Y
    rw [if_pos rfl, tpKTerm_support, neg_mul, mul_neg, ← hp.2.2.2.2.1, two_smul]
    abel
  rw [if_neg hj, sub_eq_zero]
  by_cases hY : ToricShape Y
  · change ∃ k, tpSupp k = Y at hY
    obtain ⟨k, rfl⟩ := hY
    rw [tpKTerm_support]
    exact (hp.2.2.2.2.2 k (fun h => hi (congrArg tpSupp h))
      (fun h => hj (congrArg tpSupp h))).neg_right.symm.eq
  · rw [tpKTerm_zero hY, zero_mul, mul_zero]

theorem tpKH_move (hp : TpPair i j U) {D : Finset ToricSite}
    (hi : tpSupp i ⊆ D) (hj : tpSupp j ⊆ D) :
    U * ((2 : ℂ) • (tpS i + tpS j) + tpKH D) = tpKH D * U := by
  rw [mul_add, ← eq_sub_iff_add_eq, mul_smul_comm, mul_add, smul_add,
    tpKH, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [tpKTerm_delta hp]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_powerset.mpr hi), if_pos (Finset.mem_powerset.mpr hj)]

end StationaryStates.Common
