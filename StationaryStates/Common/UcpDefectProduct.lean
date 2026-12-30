import StationaryStates.Common.UcpDefectEnergy
import StationaryStates.Common.HalfDifference

/-! Fubini for the weighted Hilbert–Schmidt energy on the open strip. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem boxJump_continuous (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian) (S : Obs ι) :
    Continuous (fun u => boxJump β κ u H S) := by
  simp_rw [boxJump_components β κ hκ H hH]
  unfold jumpMultiplier
  fun_prop

omit [DecidableEq ι] in
theorem hsNorm_continuous : Continuous (hsNorm (ι := ι)) := by
  simp_rw [show (hsNorm (ι := ι)) = fun A => ‖hsVector A‖ from
    funext fun A => (hsVector_norm A).symm]
  fun_prop

theorem halfDifference_continuous (ρ : Density ι) : Continuous (halfDifference ρ) := by
  unfold halfDifference
  fun_prop

theorem entropyStrip_ae :
    ∀ᵐ z ∂((volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2))).prod (volume : Measure ℝ)),
      |z.1| < (1/2:ℝ) := by
  have ha : ∀ᵐ s ∂volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2)), |s| < 1/2 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => abs_lt.mpr hs
  exact Measure.quasiMeasurePreserving_fst.ae ha

variable (β : ℝ) (σ γ : Obs ι) (V : ℝ → Obs ι)

def defectEnergyDensity (z : ℝ × ℝ) : ℝ :=
  entropyQ β z.1 z.2 * hsSquared (weightedDefect σ γ z.1 (V z.2))

theorem defectEnergyDensity_nonneg (hβ : 0 < β) (z : ℝ × ℝ) (hs : |z.1| < 1/2) :
    0 ≤ defectEnergyDensity β σ γ V z :=
  mul_nonneg (entropyQ_pos hβ hs _).le (hsSquared_nonneg _)

theorem weightedDefect_joint (hσ : σ.PosDef) (hγ : γ.PosDef) (hV : Continuous V) :
    Continuous (fun z : ℝ × ℝ => weightedDefect σ γ z.1 (V z.2)) := by
  have hs := matrixPower_continuous σ hσ
  have hg := matrixPower_continuous γ hγ
  unfold weightedDefect thermalConj
  fun_prop

theorem defectEnergy_product (hβ : 0 < β) (hσ : σ.PosDef) (hγ : γ.PosDef)
    (hV : Continuous V)
    (hi : ∀ s : ℝ, |s| < 1/2 →
      Integrable (fun u => entropyQ β s u * hsSquared (weightedDefect σ γ s (V u))) volume)
    (ho : IntervalIntegrable
      (fun s => ∫ u, entropyQ β s u * hsSquared (weightedDefect σ γ s (V u)))
        volume (-(1/2)) (1/2)) :
    let μ := (volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2))).prod volume
    Integrable (defectEnergyDensity β σ γ V) μ ∧
      (∫ z, defectEnergyDensity β σ γ V z ∂μ) = defectEnergy β σ γ V := by
  intro μ
  have hl : (-(1/2):ℝ) ≤ 1/2 := by norm_num
  have ha : ∀ᵐ s ∂volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2)), |s| < 1/2 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => abs_lt.mpr hs
  have hw := weightedDefect_joint σ γ V hσ hγ hV
  have hm : Measurable (defectEnergyDensity β σ γ V) := by
    unfold defectEnergyDensity
    simp_rw [← hsVector_norm_sq]
    exact (entropyQ_joint_measurable β).mul (((hsVector.continuous.comp hw).norm.pow 2).measurable)
  have hint : Integrable (defectEnergyDensity β σ γ V) μ := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ha.mono fun s hs => hi s hs,?_⟩
    have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mp ho
    refine h.congr (ha.mono fun s hs => integral_congr_ae (Eventually.of_forall fun u => ?_))
    exact (Real.norm_of_nonneg (defectEnergyDensity_nonneg β σ γ V hβ (s,u) hs)).symm
  refine ⟨hint,?_⟩
  rw [integral_prod _ hint,defectEnergy,intervalIntegral.integral_of_le hl,
    integral_Ioc_eq_integral_Ioo]
  rfl

end StationaryStates.Common
