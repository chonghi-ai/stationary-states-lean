import StationaryStates.Common.OrbitExteriorLower
import StationaryStates.Common.OrbitExcise
import StationaryStates.Common.TraceStates

/-! The finite-volume lower bound of B, Lemma 6.1. Testing on all
density matrices suffices for the operator inequality. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem density_scalar_lower (σ : Density ι) (c : ℝ)
    (h : ∀ ρ : Density ι, c ≤ (σ.mat * ρ.mat).trace.re) :
    c • (1 : Obs ι) ≤ σ.mat := by
  have h1 : (c • (1 : Obs ι)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]
  have he := σ.positive.isHermitian.sub h1
  apply sub_nonneg.mp
  apply PosSemidef.nonneg
  apply he.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  obtain ⟨ρ,hρ⟩ := spectral_density _ he i
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    ρ.normalized, Matrix.trace_mul_comm] at hρ
  have hs := congrArg Complex.re hρ
  rw [Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re, Complex.ofReal_re] at hs
  exact hs ▸ sub_nonneg.mpr (h ρ)

def gibbsLowerWeight (q n : ℕ) (β S : ℝ) : ℝ :=
  ((q : ℝ)^n)⁻¹ * Real.exp (-2*β*((n : ℝ)*S))

theorem gibbsLowerWeight_pos {q : ℕ} [NeZero q] (n : ℕ) (β S : ℝ) :
    0 < gibbsLowerWeight q n β S := by
  have hq := NeZero.pos q
  unfold gibbsLowerWeight
  positivity

variable {d q : ℕ} [NeZero q] (β : ℝ) (hβ : 0 ≤ β)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    {S : ℝ} (hS : SiteStrength Φ S) {X Y : Finset (Fin d → ℤ)} (h : X ⊆ Y)

include hβ hS

theorem gibbsLocal_expectation (ρ : Density (Config X q)) :
    gibbsLowerWeight q X.card β S ≤
      ((boxGibbs β (boxHamiltonian Y q Φ) (boxHamiltonian_hermitian Y q Φ hΦ)).mat *
        regionEmbed h q ρ.mat).trace.re :=
  exterior_gibbs_lower h β hβ _ (boxHamiltonian_hermitian Y q Φ hΦ)
    _ (boxHamiltonian_hermitian (Y \ X) q Φ hΦ) _
    (excise_norm Φ X Y (NeZero.pos q) hS) ρ

theorem gibbsLocal_marginal :
    gibbsLowerWeight q X.card β S • (1 : LocalObs X q) ≤
      (restrictState h (boxGibbs β (boxHamiltonian Y q Φ)
        (boxHamiltonian_hermitian Y q Φ hΦ))).mat := by
  apply density_scalar_lower
  intro ρ
  rw [restrictState_pairing]
  exact gibbsLocal_expectation β hβ Φ hΦ hS h ρ

end StationaryStates.Common
