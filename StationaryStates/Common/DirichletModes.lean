import StationaryStates.Common.DirichletThermal

/-! A Lemma 5.2. The elementary phases include a real modular tilt.
The fixed Gaussian factor belongs to the finite family of commutators. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def epMode (a u ν : ℝ) : ℂ :=
  Complex.exp (Complex.I * (u : ℂ) * (ν : ℂ)) * (Real.exp (a*ν) : ℂ)

def epSignal {ξ : Type} [Fintype ξ] (ν : ξ → ℝ) (C : ξ → Obs ι) (a u : ℝ) : Obs ι :=
  ∑ p, epMode a u (ν p) • C p

theorem epMode_pair (a b u ν μ : ℝ) :
    star (epMode a u ν) * epMode b u μ =
      Complex.exp (Complex.I * (u : ℂ) * ((μ-ν : ℝ) : ℂ)) *
        (Real.exp (a * ν + b * μ) : ℂ) := by
  have he : Complex.exp (Complex.I * (u : ℂ) * ((μ-ν : ℝ) : ℂ)) =
      star (Complex.exp (Complex.I * (u : ℂ) * (ν : ℂ))) *
        Complex.exp (Complex.I * (u : ℂ) * (μ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_sub]
    congr 1
    ring
  rw [he, epMode, epMode, StarMul.star_mul, Real.exp_add, Complex.ofReal_mul,
    Complex.star_def, Complex.conj_ofReal]
  ring

variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

def epComm (S X : Obs ι) (p : ι × ι) : Obs ι :=
  (fHat 0 κ (jumpGap H hH p) : ℂ) •
    (jumpPiece H hH S p * X - X * jumpPiece H hH S p)

include hκ in
theorem boxJump_signal (S X : Obs ι) (a u : ℝ) :
    boxJump (-4*a) κ u H S * X - X * boxJump (-4*a) κ u H S =
      epSignal (jumpGap H hH) (epComm κ H hH S X) a u := by
  rw [boxJump_components _ κ hκ H hH, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, epSignal]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, epComm, smul_smul, epMode,
    jumpMultiplier, fHat_tilt_zero (-4*a), Complex.ofReal_mul,
    show -(-4*a) * jumpGap H hH p / 4 = a * jumpGap H hH p by ring, ← mul_assoc (Complex.exp _)]

include hκ in
theorem boxJump_signal_zero (S X : Obs ι) (u : ℝ) :
    boxJump 0 κ u H S * X - X * boxJump 0 κ u H S =
      epSignal (jumpGap H hH) (epComm κ H hH S X) 0 u := by
  simpa only [mul_zero] using boxJump_signal κ hκ H hH S X 0 u

include hκ in
theorem thermal_signal [Nonempty ι] (S X : Obs ι) (s u : ℝ) :
    let V := thermalConj (boxGibbs β H hH).mat (-s) (boxJump 0 κ u H S)
    V * X - X * V = epSignal (jumpGap H hH) (epComm κ H hH S X) (β*s) u := by
  dsimp only
  rw [thermalConj_boxJump β κ hκ, show 4*β*(-s) = -4*(β*s) by ring, boxJump_signal κ hκ H hH]

end StationaryStates.Common
