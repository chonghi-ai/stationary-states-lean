import StationaryStates.Common.GaussIDGenerator

/-! B L1721–1736. A scaled Hamiltonian has the same eigenspaces and the
rescaled Gibbs exponential. Comparing in the original frame identifies the
entire predual on any finite family of couplings. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {b : ℝ} (hb : 0 < b) (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
variable {α : Type} [Fintype α] (S : α → Obs ι)

def litScaledH (b : ℝ) (H : Obs ι) : Obs ι := (litScale b : ℂ) • H

omit [Fintype ι] [DecidableEq ι] in
include hH in
theorem litScaledH_hermitian (b : ℝ) : (litScaledH b H).IsHermitian := by
  rw [litScaledH, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, hH.eq]

include hd in
theorem litScaledH_diagonal (b : ℝ) : basisChange U (litScaledH b H) =
    diagonal (fun i => (litScaledEnergy b E i : ℂ)) := by
  rw [litScaledH, map_smul, hd, ← Matrix.diagonal_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul, litScaledEnergy, Complex.ofReal_mul]

theorem litScaledH_exp (b : ℝ) :
    NormedSpace.exp ((-(litBeta : ℂ)) • litScaledH b H) =
      NormedSpace.exp ((-(b : ℂ)) • H) := by
  rw [litScaledH, smul_smul, neg_mul, ← Complex.ofReal_mul, litBeta_scale]

theorem litScaledH_density (b : ℝ) : thermalDensity litBeta (litScaledH b H) =
    thermalDensity b H := by
  simp only [thermalDensity, litScaledH_exp]

include hb hH hd in
theorem litPreGen_eq_timePreGen (ρ : Obs ι) :
    litPreGen b H E U S ρ = (litRate : ℂ) • timePreGen litBeta litKappa litKappa_pos
      (litScaledH b H) (litScaledH_hermitian H hH b) S ρ := by
  apply EquivLike.injective (basisChange U)
  rw [litPreGen_basis hb H hH E U hd, map_smul,
    timePreGen_basis _ _ _ _ _ _ U (litScaledH_diagonal H E U hd b)]

include hb hH hd in
theorem litPreGen_frame_independent (D : ι → ℝ) (V : unitary (Obs ι))
    (hV : basisChange V H = diagonal (fun i => (D i : ℂ))) (ρ : Obs ι) :
    litPreGen b H E U S ρ = litPreGen b H D V S ρ := by
  rw [litPreGen_eq_timePreGen hb H hH E U hd, litPreGen_eq_timePreGen hb H hH D V hV]

include hb hH hd in
theorem litPreGen_sqrt_eight (h : b = Real.sqrt 8) (ρ : Obs ι) :
    litPreGen b H E U S ρ =
      (litRate : ℂ) • timePreGen litBeta litKappa litKappa_pos H hH S ρ := by
  have hscale : litScaledH b H = H := by
    rw [litScaledH, litScale, h, div_self (by positivity), Complex.ofReal_one, one_smul]
  rw [litPreGen_eq_timePreGen hb H hH E U hd]
  simp only [hscale]

end StationaryStates.Common
