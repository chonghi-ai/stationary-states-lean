import StationaryStates.Common.UcpDefectBound
import StationaryStates.Common.EntropyLower

/-! The finite-cost condition for a measurable scalar test in A, Proposition 5.3.
It is an actual L¹ condition on the product, so it also supplies the a.e.
finiteness of the inner cost and the existence of the original test integral. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter

def FiniteDefectWeight (β : ℝ) (φ : ℝ → ℂ) : Prop :=
  Integrable (fun p : ℝ × ℝ => ‖φ p.2‖^2 / entropyQ β p.1 p.2)
    ((volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2))).prod volume)

def defectWeightCost (β : ℝ) (φ : ℝ → ℂ) : ℝ :=
  Real.sqrt ((∫ s in (-(1/2):ℝ)..1/2, ∫ u, ‖φ u‖^2 / entropyQ β s u) / 4)

theorem entropyQ_joint_measurable (β : ℝ) :
    Measurable (fun p : ℝ × ℝ => entropyQ β p.1 p.2) := by
  have h : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      (gaussianKernel (z.1.2-z.2)).re * entropyP β z.1.1 z.2) := by
    unfold entropyP gaussianKernel
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

def entropyCost (β : ℝ) (φ : ℝ → ℂ) (s : ℝ) : ℝ :=
  ∫ u, ‖φ u‖^2 / entropyQ β s u

def entropyKappa (β : ℝ) (φ : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ s in (-(1/2):ℝ)..1/2, entropyCost β φ s)

theorem defectWeightCost_eq (β : ℝ) (φ : ℝ → ℂ) :
    defectWeightCost β φ = entropyKappa β φ / 2 := by
  rw [defectWeightCost,Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  rfl

variable {β : ℝ} {φ : ℝ → ℂ}

theorem FiniteDefectWeight.inner (h : FiniteDefectWeight β φ) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2)),
      Integrable (fun u => ‖φ u‖^2 / entropyQ β s u) volume :=
  Integrable.prod_right_ae h

theorem FiniteDefectWeight.outer (h : FiniteDefectWeight β φ) :
    IntervalIntegrable (fun s => ∫ u, ‖φ u‖^2 / entropyQ β s u) volume (-(1/2)) (1/2) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2)).mpr
    (Integrable.integral_prod_left h)

theorem FiniteDefectWeight.integrable (h : FiniteDefectWeight β φ)
    (hβ : 0 < β) (hφ : Measurable φ) : Integrable φ volume := by
  haveI hne : (ae (volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2)))).NeBot := by
    rw [ae_neBot,ne_eq,Measure.restrict_eq_zero,Real.volume_Ioo]
    norm_num
  obtain ⟨s,hc,hs⟩ := (h.inner.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact finite_weight_integrable hφ (entropyQ_integrable hβ (abs_lt.mpr hs))
    (entropyQ_pos hβ (abs_lt.mpr hs)) hc

theorem finiteDefectWeight_of_uniform (hβ : 0 < β) (hφ : Measurable φ) (D : ℝ)
    (hd : ∀ s : ℝ, |s| < 1/2 → Integrable (fun u => ‖φ u‖^2 / entropyQ β s u) volume ∧
      (∫ u, ‖φ u‖^2 / entropyQ β s u) ≤ D) :
    FiniteDefectWeight β φ := by
  let μ := volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2))
  let f := fun p : ℝ × ℝ => ‖φ p.2‖^2 / entropyQ β p.1 p.2
  have hm : Measurable f :=
    (((hφ.comp measurable_snd).norm).pow_const 2).div (entropyQ_joint_measurable β)
  have ha : ∀ᵐ s ∂μ, |s| < 1/2 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => abs_lt.mpr hs
  refine (integrable_prod_iff (μ := μ) (ν := volume) hm.aestronglyMeasurable).mpr
    ⟨ha.mono fun s hs => (hd s hs).1,?_⟩
  haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
  refine (integrable_const D).mono'
    (hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
  filter_upwards [ha] with s hs
  have hn (u : ℝ) : 0 ≤ f (s,u) := div_nonneg (sq_nonneg _) (entropyQ_pos hβ hs u).le
  simp only [Real.norm_eq_abs,abs_of_nonneg (hn _),
    abs_of_nonneg (integral_nonneg (f := fun u => f (s,u)) hn)]
  exact (hd s hs).2

theorem defectWeightCost_of_uniform (h : FiniteDefectWeight β φ) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ s : ℝ, |s| < 1/2 → (∫ u, ‖φ u‖^2 / entropyQ β s u) ≤ 4*D^2) :
    defectWeightCost β φ ≤ D := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨hD, (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr ?_⟩
  have he := intervalIntegral.integral_mono_on_of_le_Ioo
    (g := fun _ => 4*D^2) (by norm_num : (-(1/2):ℝ) ≤ 1/2)
    h.outer (intervalIntegrable_const) (fun s hs => hd s (abs_lt.mpr hs))
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  linarith

end StationaryStates.Common
