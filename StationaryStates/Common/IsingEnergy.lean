import StationaryStates.Common.IsingPerm

/-! A Lemma 9.3. Evaluate the finite-volume drift and the two Gaussian
jump terms for any diagonal energy and any involutive spin flip. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (β κ : ℝ) (E : ι → ℝ) (p : ι → ι) (hp : Function.Injective p)
    (v : ι → ℂ) (hv : ∀ i, star (v i) * v i = 1) (S : Bool → Obs ι)
    (hX : S false = isingPerm p (fun _ => 1)) (hZ : S true = isingPerm id v)

include hp hv hX hZ

theorem energyX_ising :
    energyX β κ E S = diagonal (fun i => (isingRate β κ (E (p i)-E i) : ℂ) + 1) := by
  have h1 := energyJump_ising_sandwich β κ 0 E p hp (fun _ => 1) (by simp) (fun _ => 1)
  have h2 := energyJump_ising_sandwich β κ 0 E id Function.injective_id v hv (fun _ => 1)
  simp only [id_eq, sub_self, isingRate_zero, Complex.ofReal_one, mul_one,
    diagonal_one] at h1 h2
  rw [energyX, Fintype.sum_bool, hX, hZ, h1, h2, add_comm]
  ext i j : 2
  by_cases hij : i = j
  · subst j; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

theorem energyK_ising :
    energyK β κ E S = diagonal (fun i =>
      ((isingRate β κ (E (p i)-E i) + 1 : ℝ) : ℂ) / 2) := by
  rw [energyK, energyX_ising β κ E p hp v hv S hX hZ]
  ext i j : 2
  by_cases hij : i = j
  · subst j
    simp [energyFilter, kHat, wHat]
    ring
  · simp [energyFilter, Matrix.diagonal_apply_ne _ hij]

open MeasureTheory ProbabilityTheory in
theorem energyGen_ising (f : ι → ℂ) :
    energyGen β κ E S (diagonal f) =
      diagonal (fun i => (isingRate β κ (E (p i)-E i) : ℂ) * (f (p i)-f i)) := by
  have h1 (s) := energyJump_ising_sandwich β κ s E p hp (fun _ => 1) (by simp) f
  have h2 (s) := energyJump_ising_sandwich β κ s E id Function.injective_id v hv f
  rw [energyGen_apply, energyK_ising β κ E p hp v hv S hX hZ, Fintype.sum_bool, hX, hZ]
  simp only [h1, h2, id_eq, sub_self, isingRate_zero, Complex.ofReal_one, one_mul,
    integral_const, probReal_univ, one_smul, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j : 2
  by_cases hij : i = j
  · subst j
    simp
    ring
  · simp [Matrix.diagonal_apply_ne _ hij]

end StationaryStates.Common
