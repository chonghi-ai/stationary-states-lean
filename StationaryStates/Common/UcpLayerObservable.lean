import StationaryStates.Common.UcpLayerScale
import StationaryStates.Common.UcpLayerEnergy

/-! The positive observable Y and its exact decomposition. The remainder
is the same logarithmic test on the smaller region D. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d q : ℕ} [NeZero q] (β : ℝ) (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Λ W : Finset (Fin d → ℤ)} (h : D ⊆ Λ)
    (σ : Density (Config Λ q)) (b : ℝ)

def layerTest {Λ : Finset (Fin d → ℤ)} (σ : Density (Config Λ q)) : LocalObs Λ q :=
  cfc Real.log σ.mat + β • boxHamiltonian Λ q Φ

def layerY (h : D ⊆ Λ) (σ : Density (Config Λ q)) (b : ℝ) : LocalObs Λ q :=
  conditionalSurprisal h σ + β • (b • (1 : LocalObs Λ q) - nestedEnergy Φ h)

theorem layerTest_split (hd : (restrictState h σ).mat.PosDef) :
    layerTest β Φ σ = -layerY β Φ h σ b + regionEmbed h q (layerTest β Φ (restrictState h σ)) +
      (Real.log (Fintype.card (Config (Λ \ D) q)) + β*b) • (1 : LocalObs Λ q) := by
  have hr : 0 < (Fintype.card (Config (Λ \ D) q) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hm (A : LocalObs D q) : regionEmbed h q (β • A) = β • regionEmbed h q A := by
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  rw [layerY,conditionalSurprisal,entropyX,cfcLog_embed_smul (regionEmbed h q) _ hd _ hr,
    layerTest,layerTest,map_add,hm,nestedEnergy,smul_sub,smul_sub,smul_smul,add_smul]
  abel

theorem layerY_positive (hΦ : ∀ Z, (Φ Z).IsHermitian) (hσ : σ.mat.PosDef)
    (hβ : 0 ≤ β) (hb : ‖nestedEnergy Φ h‖ ≤ b) :
    (layerY β Φ h σ b).PosSemidef :=
  (conditionalSurprisal_bound h σ hσ).1.add
    ((layerEnergy_shift Φ h hΦ hb).1.smul hβ)

theorem layerY_lift (g : Λ ⊆ W) (ρ : Density (Config W q)) (hm : restrictState g ρ = σ)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (hσ : σ.mat.PosDef)
    (hβ : 0 ≤ β) (hb : ‖nestedEnergy Φ h‖ ≤ b) :
    hsNorm (regionEmbed g q (layerY β Φ h σ b) * CFC.sqrt ρ.mat) ≤
      Real.sqrt (surprisalConstant (Fintype.card (Config (Λ \ D) q) : ℝ)) + 2*β*b := by
  have hσ' : (restrictState g ρ).mat.PosDef := hm.symm ▸ hσ
  have hu := (conditionalSurprisal_lift h g ρ hσ').2
  rw [hm] at hu
  rw [layerY,map_add,add_mul]
  refine (hsNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Real.le_sqrt_of_sq_le hu)
  · refine (hsNorm_sqrt_density ρ _).trans ?_
    rw [regionEmbed_norm _ (NeZero.pos q),norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ]
    exact (mul_le_mul_of_nonneg_left (layerEnergy_shift Φ h hΦ hb).2 hβ).trans_eq (by ring)

end StationaryStates.Common
