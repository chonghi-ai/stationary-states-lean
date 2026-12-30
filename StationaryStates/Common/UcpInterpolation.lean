import StationaryStates.Common.UcpPower
import StationaryStates.Common.UcpDefect

/-! A single modular interpolation at arbitrary scale gives both A (expose)
and A (interp). The two positive matrices need not commute. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem modularCurve_deriv (σ γ : Obs ι) (hσ : σ.PosDef) (hγ : γ.PosDef)
    (V : Obs ι) (a s : ℝ) :
    HasDerivAt (fun t => matrixPower σ (a*(1/2+t)) * thermalConj γ (-(a*t)) V *
      matrixPower σ (a*(1/2-t)))
    ((-a) • (matrixPower σ (a*(1/2+s)) *
      (thermalConj γ (-(a*s)) V * entropyX σ γ - entropyX σ γ * thermalConj γ (-(a*s)) V) *
      matrixPower σ (a*(1/2-s)))) s := by
  have h₁ : HasDerivAt (fun t => a*(1/2+t)) a s := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id s).const_add (1/2)).const_mul a)
  have h₂ : HasDerivAt (fun t => a*t) a s := by
    simpa using ((hasDerivAt_id s).const_mul a)
  have h₃ : HasDerivAt (fun t => a*(1/2-t)) (-a) s := by
    simpa only [id_eq,mul_neg,mul_one] using (((hasDerivAt_id s).const_sub (1/2)).const_mul a)
  have h := ((matrixPower_deriv σ hσ _).scomp s h₁).mul
    ((((matrixPower_deriv γ hγ _).scomp s h₂.neg).mul_const V).mul
      ((matrixPower_deriv γ hγ _).scomp s h₂))
  have hd := h.mul ((matrixPower_deriv σ hσ _).scomp s h₃)
  simp only [thermalConj, neg_neg]
  convert hd using 1
  simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, entropyX,
    matrixPower_log_commute γ hγ (-(a*s)),matrixPower_log_commute σ hσ (a*(1/2-s)),
    neg_smul, Matrix.mul_smul, Matrix.smul_mul, mul_neg, neg_mul, add_mul, mul_add,
    ← smul_neg, ← smul_add]
  congr 1
  noncomm_ring

theorem modularInterpolation (σ γ : Obs ι) (hσ : σ.PosDef) (hγ : γ.PosDef)
    (V : Obs ι) (a : ℝ) :
    thermalConj γ (a/2) V * matrixPower σ a - matrixPower σ a * thermalConj γ (-(a/2)) V =
      a • ∫ s in (-(1/2):ℝ)..1/2, matrixPower σ (a*(1/2+s)) *
        (thermalConj γ (-(a*s)) V * entropyX σ γ - entropyX σ γ * thermalConj γ (-(a*s)) V) *
        matrixPower σ (a*(1/2-s)) := by
  have hs := matrixPower_continuous σ hσ
  have hg := matrixPower_continuous γ hγ
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -(1/2)) (b := 1/2) (fun t _ => modularCurve_deriv σ γ hσ hγ V a t)
    (Continuous.intervalIntegrable (by unfold thermalConj; fun_prop) _ _)
  rw [intervalIntegral.integral_smul,neg_smul] at h
  have he₁ : (1:ℝ)/2+1/2 = 1 := by norm_num
  have he₂ : (1:ℝ)/2- -(1/2) = 1 := by norm_num
  simp only [he₁,he₂,sub_self,add_neg_cancel,mul_zero,mul_one,mul_neg,neg_neg,
    matrixPower_zero σ hσ,one_mul,mul_one,show a*(1/2) = a/2 by ring] at h
  rw [← neg_inj,neg_sub,h]

theorem lemma52_expose (σ γ : Obs ι) (hσ : σ.PosDef) (hγ : γ.PosDef) (V : Obs ι) :
    thermalConj γ (1/2) V * σ - σ * thermalConj γ (-(1/2)) V =
      ∫ s in (-(1/2):ℝ)..1/2, matrixPower σ (1/2+s) *
        (thermalConj γ (-s) V * entropyX σ γ - entropyX σ γ * thermalConj γ (-s) V) *
        matrixPower σ (1/2-s) := by
  simpa only [matrixPower_one σ hσ,one_smul,one_mul] using modularInterpolation σ γ hσ hγ V 1

theorem proposition53_interp (σ γ : Obs ι) (hσ : σ.PosDef) (hγ : γ.PosDef) (V : Obs ι) :
    thermalConj γ (1/4) V * CFC.sqrt σ - CFC.sqrt σ * thermalConj γ (-(1/4)) V =
      ((1:ℝ)/2) • ∫ s in (-(1/2):ℝ)..1/2, weightedDefect σ γ s V := by
  simpa only [weightedDefect,matrixPower_half σ hσ,show (1:ℝ)/2/2 = 1/4 by norm_num,
    show ∀ s : ℝ, 1/2*(1/2+s) = (1+2*s)/4 by intro s; ring,
    show ∀ s : ℝ, 1/2*(1/2-s) = (1-2*s)/4 by intro s; ring,
    show ∀ s : ℝ, 1/2*s = s/2 by intro s; ring] using modularInterpolation σ γ hσ hγ V (1/2)

end StationaryStates.Common
