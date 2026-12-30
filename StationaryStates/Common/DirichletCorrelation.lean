import StationaryStates.Common.DirichletModes
import StationaryStates.Common.DirichletFourier

/-! The Hermitian two-frequency kernel of A Lemma 5.2 and its finite
expansion. The sign of the frequency difference comes from the first
argument of the trace pairing. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {ξ : Type} [Fintype ξ] (σ : Obs ι) (ν : ξ → ℝ) (C : ξ → Obs ι)

def epKernel (s : ℝ) (A B : Obs ι) : ℂ :=
  (Aᴴ * (matrixPower σ (1/2+s) * B * matrixPower σ (1/2-s))).trace

def epGap (ν : ξ → ℝ) (p : ξ × ξ) : ℝ := ν p.2 - ν p.1

def epAmplitude (s a b : ℝ) (p : ξ × ξ) : ℂ :=
  (Real.exp (a * ν p.1 + b * ν p.2) : ℂ) * epKernel σ s (C p.1) (C p.2)

theorem epKernel_conj (s : ℝ) (A B : Obs ι) :
    star (epKernel σ s A B) = epKernel σ s B A := by
  rw [epKernel, epKernel, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (matrixPower_hermitian _ _).eq, (matrixPower_hermitian _ _).eq, Matrix.mul_assoc,
    Matrix.trace_mul_comm (matrixPower σ (1/2-s))]
  simp only [Matrix.mul_assoc]

theorem epKernel_continuous (hσ : σ.PosDef) (A B : Obs ι) :
    Continuous (fun s => epKernel σ s A B) := by
  have hp := matrixPower_continuous σ hσ
  let T := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  exact T.continuous.comp (show Continuous (fun s : ℝ =>
    Aᴴ * (matrixPower σ (1/2+s) * B * matrixPower σ (1/2-s))) by fun_prop)

omit [Fintype ξ] in
theorem epAmplitude_continuous (hσ : σ.PosDef) (a b : ℝ → ℝ) (ha : Continuous a)
    (hb : Continuous b) (p : ξ × ξ) :
    Continuous (fun s => epAmplitude σ ν C s (a s) (b s) p) :=
  (show Continuous (fun s => (Real.exp (a s * ν p.1 + b s * ν p.2) : ℂ)) by
    fun_prop).mul (epKernel_continuous σ hσ _ _)

theorem epKernel_signal (s a b u : ℝ) :
    epKernel σ s (epSignal ν C a u) (epSignal ν C b u) =
      epWave (epGap ν) (epAmplitude σ ν C s a b) u := by
  rw [epKernel, epSignal, epSignal, Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum,
    epWave, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, epMode_pair, Matrix.trace_smul, smul_eq_mul, epGap, epAmplitude, epKernel]
  exact mul_assoc _ _ _

end StationaryStates.Common
