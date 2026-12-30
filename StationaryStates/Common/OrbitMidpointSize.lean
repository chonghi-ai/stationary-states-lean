import StationaryStates.Common.OrbitVolume
import StationaryStates.Common.OrbitMixture
import StationaryStates.Common.OrbitFaithfulKMS
import StationaryStates.Common.WeightedHamiltonian

/-! B, equation (size). The logarithm is cfc Real.log on a strictly
positive local matrix. The Hamiltonian estimate covers arbitrary subsums. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] (β : ℝ) (hβ : 0 ≤ β)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (h0 : Φ ∅ = 0)
    {S : ℝ} (hs : 0 ≤ S) (hS : SiteStrength Φ S)

include hβ

theorem interaction_volume_half (X : Finset (Fin d → ℤ)) {A : LocalObs X q}
    (ha : ‖A‖ ≤ (X.card : ℝ)*S) :
    β*‖A‖ ≤ (gibbsVolumeRate q β S + 1) * X.card / 2 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q : 1 ≤ q)
  refine (mul_le_mul_of_nonneg_left ha hβ).trans ?_
  rw [gibbsVolumeRate]
  have hh := mul_nonneg (Real.log_nonneg hq) (Nat.cast_nonneg (α := ℝ) X.card)
  linarith only [hh, Nat.cast_nonneg (α := ℝ) X.card]

include hs h0 hS

theorem midpoint_size {ν ω : QuasiLocal d q →L[ℂ] ℂ}
    (hν : QuasiState ν) (hω : QuasiState ω)
    (X : Finset (Fin d → ℤ)) (hx : X.Nonempty)
    (hw : gibbsLowerWeight q X.card β S • (1 : LocalObs X q) ≤ (hω.density X).mat) :
    let M := ((hν.midpoint hω).density X).mat
    let b := (gibbsVolumeRate q β S + 1) * X.card
    M.PosDef ∧ 0 ≤ -cfc Real.log M ∧ -cfc Real.log M ≤ b • (1 : LocalObs X q) ∧
    (∀ D ⊆ X.powerset, β*‖∑ Z ∈ D, ambientInteraction Φ X Z‖ ≤ b/2) ∧
    (letI : CStarAlgebra (LocalObs X q) := {}
     realOscillation (cfc Real.log M + β • boxHamiltonian X q Φ) ≤ b) := by
  intro M b
  have hM := hν.midpoint_lower hω X hw
  have hc := half_pos (gibbsLowerWeight_pos (q := q) X.card β S)
  have hb : 0 ≤ b := mul_nonneg (add_nonneg (gibbsVolumeRate_nonneg hβ hs) zero_le_one)
    (Nat.cast_nonneg _)
  obtain ⟨h₁,h₂,h₃⟩ := density_log_window _ hc hb
    (gibbsLowerWeight_half_log β S (Finset.card_pos.mpr hx)) hM
  refine ⟨posDef_of_positive_scalar_lower hc hM,h₁,h₂,fun D hD => ?_,?_⟩
  · exact interaction_volume_half β hβ X (interaction_subsum_norm Φ hS h0 X D hD)
  · letI : CStarAlgebra (LocalObs X q) := {}
    obtain ⟨_,_,hl⟩ := realOscillation_min (cfc Real.log M + β • boxHamiltonian X q Φ)
    refine (hl (-b/2)).trans ?_
    rw [add_sub_right_comm]
    have hh := interaction_volume_half β hβ X
      (boxHamiltonian_incidence Φ X (NeZero.pos q) h0 hS)
    refine (norm_add_le _ _).trans ((add_le_add h₃ ?_).trans_eq (add_halves b))
    rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ]

end StationaryStates.Common
