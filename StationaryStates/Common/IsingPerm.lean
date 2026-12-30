import StationaryStates.Common.IsingRate

/-! A signed permutation in the configuration basis. The weighted
flip is still a permutation times a diagonal multiplier, so phases
cancel on the diagonal observables. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def isingPerm (p : ι → ι) (v : ι → ℂ) : Obs ι :=
  Matrix.of fun i j => if i = p j then v j else 0

theorem isingPerm_sandwich (p : ι → ι) (hp : Function.Injective p)
    (v f : ι → ℂ) :
    (isingPerm p v)ᴴ * diagonal f * isingPerm p v =
      diagonal (fun i => (star (v i) * v i) * f (p i)) := by
  ext i j : 2
  rw [Matrix.mul_apply, Finset.sum_eq_single (p j)]
  · rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    by_cases hij : i = j
    · subst j
      simp [isingPerm, mul_right_comm]
    · have hne := mt (@hp _ _) (Ne.symm hij)
      simp [isingPerm, hne, Matrix.diagonal_apply_ne _ hij]
  · intro k _ hne
    simp [isingPerm, hne]
  · simp

omit [Fintype ι] in
theorem energyJump_isingPerm (β κ s : ℝ) (E : ι → ℝ) (p : ι → ι) (v : ι → ℂ) :
    energyJump β κ s E (isingPerm p v) =
      isingPerm p (fun i => jumpMultiplier β κ s (E (p i) - E i) * v i) := by
  ext i j : 2
  simp only [energyJump, energyFilter, isingPerm, Matrix.of_apply]
  split <;> simp_all

theorem jumpMultiplier_abs_sq (β κ s Δ : ℝ) :
    star (jumpMultiplier β κ s Δ) * jumpMultiplier β κ s Δ =
      (isingRate β κ Δ : ℂ) := by
  have hp : star (Complex.exp (Complex.I*(s:ℂ)*(Δ:ℂ))) *
      Complex.exp (Complex.I*(s:ℂ)*(Δ:ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, neg_mul, neg_mul, neg_add_cancel,
      Complex.exp_zero]
  rw [jumpMultiplier, StarMul.star_mul, ← isingRate_square, Complex.ofReal_pow,
    show star (fHat β κ Δ : ℂ) = (fHat β κ Δ : ℂ) from Complex.conj_ofReal _]
  linear_combination (fHat β κ Δ : ℂ)^2 * hp

theorem energyJump_ising_sandwich (β κ s : ℝ) (E : ι → ℝ) (p : ι → ι)
    (hp : Function.Injective p) (v : ι → ℂ) (hv : ∀ i, star (v i)*v i = 1) (f : ι → ℂ) :
    let L := energyJump β κ s E (isingPerm p v)
    Lᴴ * diagonal f * L = diagonal (fun i =>
      (isingRate β κ (E (p i)-E i) : ℂ) * f (p i)) := by
  dsimp only
  rw [energyJump_isingPerm, isingPerm_sandwich p hp]
  refine congrArg diagonal (funext fun i => ?_)
  rw [StarMul.star_mul, mul_assoc (star (v i)), ← mul_assoc (star (jumpMultiplier _ _ _ _)),
    jumpMultiplier_abs_sq, mul_left_comm (star (v i)), hv, mul_one]

end StationaryStates.Common
