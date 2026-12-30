import StationaryStates.Common.UcpDefectProduct

/-! A weighted absolute integral of the quarter-time defect. The norm is
taken before integration in the time variable, as required by B §4. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (σ γ : Obs ι) (V : ℝ → Obs ι) (φ : ℝ → ℂ)

theorem defect_norm_in_strip (hσ : σ.PosDef) (hγ : γ.PosDef) (B : Obs ι) :
    hsNorm (thermalConj γ (1/4) B * CFC.sqrt σ - CFC.sqrt σ * thermalConj γ (-(1/4)) B) ≤
      (1/2) * ∫ s in Set.Ioo (-(1/2):ℝ) (1/2), hsNorm (weightedDefect σ γ s B) := by
  have hsm (r : ℝ) (A : Obs ι) : hsVector (r • A) = r • hsVector A :=
    (hsVector.restrictScalars ℝ).map_smul r A
  rw [proposition53_interp σ γ hσ hγ,← hsVector_norm,hsm,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2),
    ← hsVector.intervalIntegral_comp_comm ((weightedDefect_continuous σ γ hσ hγ B).intervalIntegrable _ _),
    intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2),integral_Ioc_eq_integral_Ioo]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : 0 ≤ (1:ℝ)/2)
  simp_rw [← hsVector_norm]
  exact norm_integral_le_integral_norm _

theorem defect_fubini (hβ : 0 < β) (hσ : σ.PosDef) (hγ : γ.PosDef) (hV : Continuous V)
    (hm : Measurable φ) (hf : FiniteDefectWeight β φ)
    (hi : ∀ s : ℝ, |s| < 1/2 →
      Integrable (fun u => entropyQ β s u * hsSquared (weightedDefect σ γ s (V u))) volume)
    (ho : IntervalIntegrable
      (fun s => ∫ u, entropyQ β s u * hsSquared (weightedDefect σ γ s (V u)))
        volume (-(1/2)) (1/2)) :
    let D := fun u => thermalConj γ (1/4) (V u) * CFC.sqrt σ -
      CFC.sqrt σ * thermalConj γ (-(1/4)) (V u)
    Integrable (fun u => ‖φ u‖ * hsNorm (D u)) volume ∧
      (∫ u, ‖φ u‖ * hsNorm (D u)) ≤
        (1/2) * entropyKappa β φ * Real.sqrt (defectEnergy β σ γ V) := by
  intro D
  let μ := volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2))
  let ν := μ.prod (volume : Measure ℝ)
  let f := fun z : ℝ × ℝ => ‖φ z.2‖ * hsNorm (weightedDefect σ γ z.1 (V z.2))
  let g := fun z : ℝ × ℝ => ‖φ z.2‖^2 / entropyQ β z.1 z.2
  let h := defectEnergyDensity β σ γ V
  obtain ⟨hi',he⟩ := defectEnergy_product β σ γ V hβ hσ hγ hV hi ho
  have hg : Integrable g ν := hf
  have hng : ∀ᵐ z ∂ν, 0 ≤ g z := entropyStrip_ae.mono fun z hz =>
    div_nonneg (sq_nonneg _) (entropyQ_pos hβ hz z.2).le
  have hnh : ∀ᵐ z ∂ν, 0 ≤ h z := entropyStrip_ae.mono fun z hz =>
    defectEnergyDensity_nonneg β σ γ V hβ z hz
  have hnf (z) : 0 ≤ f z := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have ha : ∀ᵐ z ∂ν, ‖f z‖ ≤ Real.sqrt (g z) * Real.sqrt (h z) := by
    filter_upwards [entropyStrip_ae] with z hz
    rw [Real.norm_of_nonneg (hnf z)]
    unfold f g h defectEnergyDensity hsNorm
    rw [sqrt_weight_product _ _ _ (norm_nonneg _) (Real.sqrt_nonneg _) (entropyQ_pos hβ hz z.2)]
    simp only [Real.sq_sqrt (hsSquared_nonneg _),le_refl]
  have hw := hsNorm_continuous.comp (weightedDefect_joint σ γ V hσ hγ hV)
  have hif : Integrable f ν :=
    ((sqrt_memLp_two hg hng).integrable_mul (sqrt_memLp_two hi' hnh)).mono'
      (((hm.comp measurable_snd).norm.mul hw.measurable).aestronglyMeasurable) ha
  have hcs := norm_integral_schwarz hg hi' hng hnh ha
  have hk : Real.sqrt (∫ z, g z ∂ν) = entropyKappa β φ := by
    rw [integral_prod _ hg,entropyKappa,
      intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2),integral_Ioc_eq_integral_Ioo]
    rfl
  rw [hk,he,Real.norm_of_nonneg (integral_nonneg (f := f) hnf),integral_prod_symm _ hif] at hcs
  have hn (u) : 0 ≤ ‖φ u‖ * hsNorm (D u) := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hd (u) : ‖φ u‖ * hsNorm (D u) ≤ (1/2) * ∫ s, f (s,u) ∂μ := by
    dsimp only [f]
    rw [integral_const_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (defect_norm_in_strip σ γ hσ hγ (V u)) (norm_nonneg _)
  have hdom := hif.integral_prod_right.const_mul (1/2:ℝ)
  have hD : Continuous D := by unfold D thermalConj; fun_prop
  have hid : Integrable (fun u => ‖φ u‖ * hsNorm (D u)) volume :=
    hdom.mono' ((hm.norm.mul (hsNorm_continuous.comp hD).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hn u)]; exact hd u)
  refine ⟨hid,(integral_mono hid hdom hd).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs (by norm_num)

end StationaryStates.Common
