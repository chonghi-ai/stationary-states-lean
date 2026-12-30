import StationaryStates.Common.UcpRenyiPair
import StationaryStates.Common.UcpPredual

/-! B v4 L1870–1888. Differentiate the trace polynomial before taking
its logarithm. The derivative is valid at singular input states as well. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem opExp_matrix_deriv (P : Obs ι →ₗ[ℂ] Obs ι) (R : Obs ι) (t : ℝ) :
    HasDerivAt (fun u => opExp u P R) (P (opExp t P R)) t := by
  letI : IsTopologicalRing (Obs ι →L[ℂ] Obs ι) :=
    @NonUnitalSeminormedRing.toIsTopologicalRing (Obs ι →L[ℂ] Obs ι) _
  let T := P.toContinuousLinearMap
  have he (u : ℝ) : opExp u P R = NormedSpace.exp (u • T) R := by
    have hs : (u : ℂ) • T = u • T := by
      ext1 A
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, Complex.coe_smul]
    rw [opExp_l2_apply, ← hs]
  let ev := (ContinuousLinearMap.apply ℂ (Obs ι) R).restrictScalars ℝ
  simp only [he]
  exact ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' T t)

variable (γ : Density ι) (hγ : γ.mat.PosDef)

theorem renyiMoment_deriv {R : ℝ → Obs ι} {Y : Obs ι} {t : ℝ}
    (h : HasDerivAt R Y t) :
    HasDerivAt (fun u => renyiMoment γ (R u)) (2 * (renyiLift γ (R t) * Y).trace.re) t := by
  let W := (CFC.sqrt γ.mat)⁻¹
  let tr := Complex.reCLM.comp (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have hd := tr.hasFDerivAt.comp_hasDerivAt t (((h.const_mul W).mul_const W).mul h)
  change HasDerivAt (fun u => renyiMoment γ (R u))
    (W * Y * W * R t + W * R t * W * Y).trace.re t at hd
  have he : (W * Y * W * R t).trace = (W * R t * W * Y).trace := by
    rw [Matrix.mul_assoc (W * Y), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [Matrix.trace_add, he, Complex.add_re, ← two_mul] at hd
  exact hd

include hγ in
theorem renyiTwo_deriv (L P : Obs ι →ₗ[ℂ] Obs ι)
    (hs : ∀ X, P (CFC.sqrt γ.mat * X * CFC.sqrt γ.mat) =
      CFC.sqrt γ.mat * L X * CFC.sqrt γ.mat)
    (R : Obs ι) (t : ℝ) (ρ : Density ι) (hr : ρ.mat = opExp t P R) :
    HasDerivAt (fun u => renyiTwo γ (opExp u P R))
      (-2 * kmsDirichlet γ L (renyiLift γ ρ.mat) / renyiMoment γ ρ.mat) t := by
  have hd := renyiMoment_deriv γ (opExp_matrix_deriv P R t)
  have he := hs (renyiLift γ ρ.mat)
  rw [renyiLift_sandwich γ hγ] at he
  rw [← hr, he] at hd
  have hp : 0 < renyiMoment γ (opExp t P R) := by
    rw [← hr]
    exact zero_lt_one.trans_le (renyiMoment_ge_one γ hγ ρ)
  have hl := hd.log hp.ne'
  simp only [renyiTwo_eq_log, kmsDirichlet, kmsForm,
    (renyiLift_hermitian γ ρ.positive.isHermitian).eq, neg_mul_neg]
  rw [← hr] at hl
  exact hl

end StationaryStates.Common
