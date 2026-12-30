import StationaryStates.Common.OrbitSymmetry

/-! Normalized positive functionals on the completion and the contractive
estimate obtained from positivity of the centered square. -/
open scoped ComplexOrder
noncomputable section
namespace StationaryStates.Common

variable {d q : ℕ} [NeZero q]

def QuasiState (ν : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  ν 1 = 1 ∧ ∀ A, 0 ≤ ν (star A * A)

def QuasiInvariant (ν : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  ∀ v B, ν (latticeShift (quasiInclusion d q) v B) = ν B

variable {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)

def QuasiState.toPositive (h : QuasiState ν) :
    letI : PartialOrder (QuasiLocal d q) := CStarAlgebra.spectralOrder _
    QuasiLocal d q →ₚ[ℂ] ℂ := by
  letI : PartialOrder (QuasiLocal d q) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (QuasiLocal d q) := CStarAlgebra.spectralOrderedRing _
  exact PositiveLinearMap.mk₀ ν.toLinearMap (by
    intro B hB
    obtain ⟨C,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
    exact h.2 C)

include hν

theorem QuasiState.map_star (A : QuasiLocal d q) : ν (star A) = star (ν A) := by
  letI : PartialOrder (QuasiLocal d q) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (QuasiLocal d q) := CStarAlgebra.spectralOrderedRing _
  exact StarHomClass.map_star hν.toPositive A

theorem QuasiState.schwarz (A : QuasiLocal d q) :
    star (ν A) * ν A ≤ ν (star A * A) := by
  have h := hν.2 (A - ν A • 1)
  simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, map_sub, map_smul, hν.1, smul_eq_mul, hν.map_star, sub_self, mul_zero, sub_zero] at h
  exact sub_nonneg.mp h

theorem QuasiState.apply_le (A : QuasiLocal d q) : ‖ν A‖ ≤ ‖A‖ := by
  letI : PartialOrder (QuasiLocal d q) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (QuasiLocal d q) := CStarAlgebra.spectralOrderedRing _
  have hp : ‖ν (star A * A)‖ ≤ ‖ν 1‖ * ‖star A * A‖ :=
    hν.toPositive.norm_apply_le_of_nonneg _ (star_mul_self_nonneg A)
  have h := (CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg _)
    (hν.schwarz A)).trans hp
  rw [hν.1, norm_one, one_mul, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [sq] using h)

theorem QuasiState.norm_le_one : ‖ν‖ ≤ 1 :=
  ν.opNorm_le_bound zero_le_one (fun A => by rw [one_mul]; exact hν.apply_le A)

theorem QuasiState.norm_eq_one : ‖ν‖ = 1 := by
  haveI : Nontrivial (QuasiLocal d q) := nontrivial_of_ne (1 : QuasiLocal d q) 0 (by
    intro h
    exact one_ne_zero (hν.1.symm.trans ((congrArg ν h).trans (map_zero ν))))
  exact le_antisymm hν.norm_le_one (by simpa only [hν.1, norm_one, mul_one] using ν.le_opNorm 1)

end StationaryStates.Common
