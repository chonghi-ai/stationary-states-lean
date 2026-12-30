import StationaryStates.Common.GaussianSymbols

/-! Energy differences refer to rows minus columns. X is formed at time
zero. R and K are entrywise multipliers on X, with no integration here. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
variable {ι α : Type}

def energyFilter (E : ι → ℝ) (m : ℝ → ℂ) (A : Obs ι) : Obs ι :=
  Matrix.of fun i j => m (E i - E j) * A i j

def energyJump (β κ s : ℝ) (E : ι → ℝ) (A : Obs ι) : Obs ι :=
  energyFilter E (jumpMultiplier β κ s) A

variable [Fintype ι] [Fintype α]

def energyX (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) : Obs ι :=
  ∑ a, (energyJump β κ 0 E (F a))ᴴ * energyJump β κ 0 E (F a)

def energyR (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) : Obs ι :=
  energyFilter E (fun ν => (wHat ν : ℂ)) (energyX β κ E F)

def energyK (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) : Obs ι :=
  energyFilter E (fun ν => (kHat β ν : ℂ)) (energyX β κ E F)

/-- Each term of X is Hermitian for arbitrary input matrices. -/
theorem energyX_hermitian (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) :
    (energyX β κ E F).IsHermitian := by
  unfold Matrix.IsHermitian energyX
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun _ _ => (Matrix.isHermitian_conjTranspose_mul_self _).eq

/-- This is the sum of K and its adjoint, not a fixed-time drift equation. -/
theorem energyK_add_adjoint (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) :
    energyK β κ E F + (energyK β κ E F)ᴴ = energyR β κ E F := by
  apply Matrix.ext
  intro i j
  simp only [energyK, energyR, energyFilter, Matrix.add_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, StarMul.star_mul, (energyX_hermitian β κ E F).apply i j]
  rw [Complex.star_def, Complex.conj_ofReal, mul_comm (energyX β κ E F i j), ← add_mul,
    ← Complex.ofReal_add, ← neg_sub (E i) (E j), kHat_add_reverse]

end StationaryStates.Common
