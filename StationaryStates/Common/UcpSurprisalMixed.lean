import StationaryStates.Common.PinskerMixed
import StationaryStates.Common.UcpSurprisalOrder

/-! The two spectral frames yield a scalar measure with mass
σⱼ |⟨i|j⟩|² and spectral ratios Pᵢ/σⱼ. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] (U V : unitary (Obs ι))

theorem surprisal_pair_symm (A B : Obs ι) (i j : ι) :
    pinskerPair U V A B i j = pinskerPair U V B A i j := by
  simp only [pinskerPair,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem surprisal_pair_weight (i j : ι) : 0 ≤ pinskerPair U V 1 1 i j := by
  simp only [pinskerPair,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    mul_neg,sub_neg_eq_add,← sq]
  positivity

variable (P σ : Obs ι) (x y : ι → ℝ)
    (hp : basisChange U P = diagonal (fun i => (x i : ℂ)))
    (hs : basisChange V σ = diagonal (fun j => (y j : ℂ)))

include hp in
theorem surprisal_pair_left :
    P.trace.re = ∑ i, ∑ j, x i * pinskerPair U V 1 1 i j := by
  simpa only [conjTranspose_one,mul_one,← pinskerPair_left U V P x hp] using
    pinskerPair_sum U V (P * 1) 1

include hs in
theorem surprisal_pair_right :
    σ.trace.re = ∑ i, ∑ j, y j * pinskerPair U V 1 1 i j := by
  simpa only [conjTranspose_one,mul_one,one_mul,← pinskerPair_right U V σ y hs] using
    pinskerPair_sum U V (1 * σ) 1

include hp hs in
theorem surprisal_pair_inverse (hP : P.PosDef) :
    (matrixPower P (-1) * (σ * σ)).trace.re =
      ∑ i, ∑ j, (x i)⁻¹ * y j^2 * pinskerPair U V 1 1 i j := by
  have hm : basisChange U (matrixPower P (-1)) =
      diagonal (fun i => ((x i)⁻¹ : ℂ)) := by
    rw [matrixPower_diagonal P hP _ U x hp]
    simp only [Real.rpow_neg_one,Complex.ofReal_inv]
  have hm' : basisChange U (matrixPower P (-1)) =
      diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) := by simpa only [Complex.ofReal_inv] using hm
  have he := pinskerPair_sum U V (matrixPower P (-1) * (σ * σ)) 1
  rw [conjTranspose_one,mul_one] at he
  rw [he]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 := pinskerPair_right U V σ y hs 1 1 i j
  rw [one_mul] at h1
  rw [pinskerPair_left U V _ _ hm',pinskerPair_right U V σ y hs,h1]
  ring

include hp hs in
theorem surprisal_pair_log (hP : P.PosDef) (hσ : σ.PosDef) :
    (σ * entropyX P σ ^ 2).trace.re =
      ∑ i, ∑ j, y j * (Real.log (x i) - Real.log (y j))^2 * pinskerPair U V 1 1 i j := by
  let X := entropyX P σ
  have hx : X.IsHermitian := IsSelfAdjoint.sub
    (cfc_predicate Real.log P) (cfc_predicate Real.log σ)
  have h₁ := matrixCfc_diagonal P hP.isHermitian Real.log U x hp
  have h₂ := matrixCfc_diagonal σ hσ.isHermitian Real.log V y hs
  have he (B : Obs ι) (i j : ι) :
      pinskerPair U V X B i j = (Real.log (x i) - Real.log (y j)) * pinskerPair U V 1 B i j := by
    have ha := pinskerPair_left U V _ _ h₁ 1 B i j
    have hb := pinskerPair_right U V _ _ h₂ 1 B i j
    rw [mul_one] at ha
    rw [one_mul] at hb
    rw [sub_mul,← ha,← hb]
    simp only [X,entropyX,pinskerPair,pinskerMix,mul_sub,sub_mul,sub_apply,Complex.sub_re]
  have hh := pinskerPair_sum U V (X * σ) X
  rw [hx.eq,Matrix.trace_mul_cycle,Matrix.trace_mul_cycle] at hh
  change (σ * X ^ 2).trace.re = _
  rw [sq,← mul_assoc,hh]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pinskerPair_right U V σ y hs,he,surprisal_pair_symm _ _ 1 X,he]
  ring

end StationaryStates.Common
