import StationaryStates.Common.UcpLayerObservable
import StationaryStates.Common.NestedTransfer

/-! The bound on nonempty regions extends to every complement cut out by
the layer, including the empty complement. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d q : ℕ} [NeZero q] (β : ℝ) (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ) {S c₁ : ℝ}

theorem layerTest_size (h0 : Φ ∅ = 0) (hS : SiteStrength Φ S)
    (hsize : EntropySize β Φ hμ c₁) (D : Finset (Fin d → ℤ)) :
    letI : CStarAlgebra (LocalObs D q) := {}
    (hμ.density D).mat.PosDef ∧ realOscillation (layerTest β Φ (hμ.density D)) ≤ c₁ * D.card := by
  by_cases h : D.Nonempty
  · exact ⟨(hsize D h).1,(hsize D h).2.2⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  letI : CStarAlgebra (LocalObs (∅ : Finset (Fin d → ℤ)) q) := {}
  have hm : (hμ.density ∅).mat = 1 := by
    rw [← hμ.density_restrict (Finset.empty_subset ∅),restrictState_empty]
  have hh : boxHamiltonian ∅ q Φ = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [Finset.card_empty,Nat.cast_zero,zero_mul] using
      boxHamiltonian_incidence Φ ∅ (NeZero.pos q) h0 hS
  refine ⟨by rw [hm]; exact PosDef.one,(realOscillation_le _).trans ?_⟩
  have hlog : cfc Real.log (1 : LocalObs (∅ : Finset (Fin d → ℤ)) q) = 0 := by
    simpa only [map_one,Real.log_one,map_zero] using
      (cfc_algebraMap (A := LocalObs (∅ : Finset (Fin d → ℤ)) q) (1:ℝ) Real.log)
  rw [layerTest,hm,hlog,hh,smul_zero,add_zero,norm_zero,Finset.card_empty,Nat.cast_zero,mul_zero]

end StationaryStates.Common
