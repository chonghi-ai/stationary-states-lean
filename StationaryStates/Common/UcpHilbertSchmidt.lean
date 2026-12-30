import StationaryStates.Common.UcpInterpolation

/-! Continuous linear coordinates for the Hilbert–Schmidt norm, keeping the
operator norm on the matrix algebra throughout. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι]

def hsVector : Obs ι →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (EuclideanSpace.equiv _ ℂ).symm (fun p => A p.2 p.1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

theorem hsVector_inner (A B : Obs ι) :
    inner ℂ (hsVector A) (hsVector B) = (Aᴴ * B).trace := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply,mul_comm]
  rfl

theorem hsVector_norm_sq (A : Obs ι) : ‖hsVector A‖ ^ 2 = hsSquared A := by
  rw [hsSquared,← hsVector_inner,inner_self_eq_norm_sq_to_K]
  change _ = ((‖hsVector A‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem hsSquared_nonneg (A : Obs ι) : 0 ≤ hsSquared A := by
  rw [← hsVector_norm_sq]
  positivity

def hsNorm (A : Obs ι) : ℝ := Real.sqrt (hsSquared A)

theorem hsVector_norm (A : Obs ι) : ‖hsVector A‖ = hsNorm A := by
  rw [hsNorm, ← hsVector_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem hsNorm_pair (A B : Obs ι) :
    ‖(Aᴴ * B).trace‖ ≤ hsNorm A * hsNorm B := by
  rw [← hsVector_inner,← hsVector_norm,← hsVector_norm]
  exact norm_inner_le_norm _ _

theorem hsNorm_adjoint (A : Obs ι) : hsNorm Aᴴ = hsNorm A := by
  rw [hsNorm,hsNorm,hsSquared,hsSquared,conjTranspose_conjTranspose,Matrix.trace_mul_comm]

variable [DecidableEq ι]

def weightedDefectMap (σ γ : Obs ι) (s : ℝ) : Obs ι →L[ℂ] Obs ι :=
  LinearMap.toContinuousLinearMap {
    toFun := weightedDefect σ γ s
    map_add' := by
      intro V W
      simp only [weightedDefect,thermalConj,add_mul,mul_add,mul_sub,sub_mul]
      abel
    map_smul' := by
      intro c V
      simp only [weightedDefect,thermalConj,Matrix.smul_mul,Matrix.mul_smul,
        ← smul_sub,RingHom.id_apply]
  }

theorem weightedDefect_continuous (σ γ : Obs ι) (hσ : σ.PosDef) (hγ : γ.PosDef)
    (V : Obs ι) : Continuous (fun s => weightedDefect σ γ s V) := by
  have hs := matrixPower_continuous σ hσ
  have hg := matrixPower_continuous γ hγ
  unfold weightedDefect thermalConj
  fun_prop

end StationaryStates.Common
