import StationaryStates.Common.UcpIntegralSchwarz
import StationaryStates.Common.UcpHilbertSchmidt

/-! Two applications of Cauchy–Schwarz on the open interpolation strip.
No boundary value of q at either endpoint is required. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weightedDefect_schwarz (σ γ : Obs ι) (s : ℝ)
    (q : ℝ → ℝ) (φ : ℝ → ℂ) (V : ℝ → Obs ι)
    (hV : Integrable (fun u => φ u • V u) volume) (hp : ∀ u, 0 < q u)
    (hc : Integrable (fun u => ‖φ u‖^2 / q u) volume)
    (he : Integrable (fun u => q u * hsSquared (weightedDefect σ γ s (V u))) volume) :
    ‖hsVector (weightedDefect σ γ s (∫ u, φ u • V u))‖ ≤
      Real.sqrt (∫ u, ‖φ u‖^2 / q u) *
      Real.sqrt (∫ u, q u * hsSquared (weightedDefect σ γ s (V u))) := by
  let L := hsVector.comp (weightedDefectMap σ γ s)
  change ‖L (∫ u, φ u • V u)‖ ≤ _
  rw [← L.integral_comp_comm hV]
  refine norm_integral_schwarz hc he
    (Eventually.of_forall fun u => div_nonneg (sq_nonneg _) (hp u).le)
    (Eventually.of_forall fun u => mul_nonneg (hp u).le (hsSquared_nonneg _))
    (Eventually.of_forall fun u => ?_)
  rw [map_smul,norm_smul,sqrt_weight_product _ _ _ (norm_nonneg _) (norm_nonneg _) (hp u)]
  change _ * Real.sqrt (q u * ‖hsVector (weightedDefect σ γ s (V u))‖^2) ≤ _
  rw [hsVector_norm_sq]

theorem modular_defect_bound (σ γ : Obs ι) (hσ : σ.PosDef) (hγ : γ.PosDef)
    (q : ℝ → ℝ → ℝ) (φ : ℝ → ℂ) (V : ℝ → Obs ι)
    (hV : Integrable (fun u => φ u • V u) volume)
    (hp : ∀ s : ℝ, |s| < 1/2 → ∀ u, 0 < q s u)
    (c : ℝ → ℝ) (hc : IntervalIntegrable c volume (-(1/2)) (1/2))
    (hb : ∀ᵐ s ∂volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2)),
      Integrable (fun u => ‖φ u‖^2 / q s u) volume ∧ (∫ u, ‖φ u‖^2 / q s u) ≤ c s)
    (hi : ∀ s : ℝ, |s| < 1/2 →
      Integrable (fun u => q s u * hsSquared (weightedDefect σ γ s (V u))) volume)
    (ho : IntervalIntegrable
      (fun s => ∫ u, q s u * hsSquared (weightedDefect σ γ s (V u))) volume (-(1/2)) (1/2)) :
    let B := ∫ u, φ u • V u
    hsNorm (thermalConj γ (1/4) B * CFC.sqrt σ - CFC.sqrt σ * thermalConj γ (-(1/4)) B) ≤
      Real.sqrt ((∫ s in (-(1/2):ℝ)..1/2, c s) / 4) *
      Real.sqrt (∫ s in (-(1/2):ℝ)..1/2, ∫ u, q s u * hsSquared (weightedDefect σ γ s (V u))) := by
  intro B
  have hl : (-(1/2):ℝ) ≤ 1/2 := by norm_num
  have ha : ∀ᵐ s ∂volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2)), |s| < 1/2 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => abs_lt.mpr hs
  have hsm (r : ℝ) (A : Obs ι) : hsVector (r • A) = r • hsVector A :=
    (hsVector.restrictScalars ℝ).map_smul r A
  rw [proposition53_interp σ γ hσ hγ,← hsVector_norm,hsm,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    ← hsVector.intervalIntegral_comp_comm ((weightedDefect_continuous σ γ hσ hγ B).intervalIntegrable _ _),
    Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  conv_rhs => rw [show ∀ a b : ℝ, a/2*b = 1/2*(a*b) by intro a b; ring]
  simp only [intervalIntegral.integral_of_le hl,integral_Ioc_eq_integral_Ioo]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : 0 ≤ (1:ℝ)/2)
  refine norm_integral_schwarz ((intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mp hc)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mp ho) ?_ ?_ ?_
  · filter_upwards [ha,hb] with s hs hb'
    exact (integral_nonneg fun u => div_nonneg (sq_nonneg ‖φ u‖) (hp s hs u).le).trans hb'.2
  · filter_upwards [ha] with s hs
    exact integral_nonneg fun u => mul_nonneg (hp s hs u).le (hsSquared_nonneg _)
  · filter_upwards [ha,hb] with s hs hb'
    exact (weightedDefect_schwarz σ γ s (q s) φ V hV (hp s hs) hb'.1 (hi s hs)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb'.2) (Real.sqrt_nonneg _))

end StationaryStates.Common
