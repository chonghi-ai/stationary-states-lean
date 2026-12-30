import StationaryStates.Common.OrbitToricInteraction

/-! The projection normalization of the toric interaction has the same
supports. In every finite region its Hamiltonian is half the signed
Hamiltonian plus a scalar. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open scoped Classical

def toricOffset (Y : Finset ToricSite) : ℂ := if ToricShape Y then 1/2 else 0

def toricProjector (Y : Finset ToricSite) : LocalObs Y 4 :=
  (1/2 : ℂ) • toricInteraction Y + toricOffset Y • (1 : LocalObs Y 4)

theorem toricProjector_term {Y : Finset ToricSite} {b : Bool} {x : ToricSite}
    (he : toricSupport b x = Y) :
    toricProjector Y = (1/2 : ℂ) • (1 - toricWord Y b x) := by
  have h : ToricShape Y := ⟨(b,x),he⟩
  rw [toricProjector,toricOffset,if_pos h,toricInteraction_term he,
    smul_neg,smul_sub,sub_eq_add_neg,add_comm]

theorem toricProjector_other {Y : Finset ToricSite} (h : ¬ ToricShape Y) :
    toricProjector Y = 0 := by
  rw [toricProjector,toricOffset,if_neg h,toricInteraction_other h,zero_smul,smul_zero,add_zero]

theorem toricProjector_hermitian (Y : Finset ToricSite) :
    (toricProjector Y).IsHermitian := by
  change star (toricProjector Y) = toricProjector Y
  by_cases h : ToricShape Y
  · rw [toricProjector_term h.choose_spec,star_smul,star_sub,star_one,
      (toricWord_involution ..).1]
    norm_num
  · rw [toricProjector_other h,star_zero]

theorem toricProjector_square (Y : Finset ToricSite) :
    toricProjector Y * toricProjector Y = toricProjector Y := by
  by_cases h : ToricShape Y
  · rw [toricProjector_term h.choose_spec,smul_mul_assoc,mul_smul_comm,
      sub_mul,one_mul,mul_sub,mul_one,(toricWord_involution ..).2,
      ← neg_sub 1 (toricWord Y _ _),sub_neg_eq_add,smul_add,← add_smul]
    norm_num
  · rw [toricProjector_other h,mul_zero]

def toricConstant (D : Finset ToricSite) : ℂ := ∑ Y : ↥D.powerset, toricOffset Y.val

theorem toricProjector_energy (D : Finset ToricSite) :
    boxHamiltonian D 4 toricProjector =
      (1/2 : ℂ) • boxHamiltonian D 4 toricInteraction + toricConstant D • (1 : LocalObs D 4) := by
  simp only [boxHamiltonian,toricProjector,toricConstant,map_add,map_smul,map_one,
    Finset.sum_add_distrib,Finset.smul_sum,Finset.sum_smul]

end StationaryStates.Common
