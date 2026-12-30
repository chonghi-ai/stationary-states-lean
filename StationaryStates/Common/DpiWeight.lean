import StationaryStates.Common.DpiScalar

/-! Integral of finite mixed spectral sums, without any exchange of
infinite-dimensional spectral measures. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (σ γ : Density ι)

def dpiWeight (t : ℝ) :=
  let A := σ.positive.isHermitian
  let B := γ.positive.isHermitian
  ∑ i, ∑ j, dpiKernel (A.eigenvalues i) (B.eigenvalues j) t *
    pinskerPair A.eigenvectorUnitary B.eigenvectorUnitary 1 1 i j

theorem dpiWeight_continuous (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef) :
    ContinuousOn (fun t => (1-t)*dpiWeight σ γ t) (Set.Icc (0:ℝ) 1) := by
  apply (continuousOn_const.sub continuousOn_id).mul
  exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
    (dpiKernel_continuous (hσ.eigenvalues_pos i) (hγ.eigenvalues_pos j)).mul continuousOn_const

theorem dpiWeight_integral (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef) :
    (∫ t in (0:ℝ)..1, (1-t)*dpiWeight σ γ t) = relativeEntropy σ γ := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let V := hγ.isHermitian.eigenvectorUnitary
  let x := hσ.isHermitian.eigenvalues
  let y := hγ.isHermitian.eigenvalues
  let f := fun i j t => (1-t)*dpiKernel (x i) (y j) t * pinskerPair U V 1 1 i j
  have hi (i j) : IntervalIntegrable (f i j) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact ((continuousOn_const.sub continuousOn_id).mul
      (dpiKernel_continuous (hσ.eigenvalues_pos i) (hγ.eigenvalues_pos j))).mul continuousOn_const
  have he := pinsker_trace_entropy U V σ.mat γ.mat x y
    (box_diagonal σ.mat hσ.isHermitian) (box_diagonal γ.mat hγ.isHermitian)
    (matrixCfc_basis σ.mat hσ.isHermitian Real.log)
    (matrixCfc_basis γ.mat hγ.isHermitian Real.log)
  rw [Matrix.trace_sub, σ.normalized, γ.normalized, sub_self, Complex.zero_re, sub_zero] at he
  rw [relativeEntropy, he]
  simp only [dpiWeight, Finset.mul_sum, ← mul_assoc ((1:ℝ)-_)]
  change (∫ t in (0:ℝ)..1, ∑ i, ∑ j, f i j t) = _
  have hj (i) : IntervalIntegrable (fun t => ∑ j, f i j t) MeasureTheory.volume 0 1 := by
    have heq : (fun t => ∑ j, f i j t) = ∑ j, f i j := by
      funext t
      rw [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ (fun j _ => hi i j)
  rw [intervalIntegral.integral_finset_sum (f := fun i t => ∑ j, f i j t) (fun i _ => hj i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finset_sum (f := f i) (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]
  rw [intervalIntegral.integral_mul_const, dpiKernel_integral (hσ.eigenvalues_pos i)
    (hγ.eigenvalues_pos j)]

end StationaryStates.Common
