import StationaryStates.Common.GaussIDScaling

/-! B Lemma 8.4, finite interaction and site formulation. The sum over sites
allows different finite coupling types. No range restriction is needed. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise

section Sum
variable {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ]
    {α : ξ → Type} [∀ x, Fintype (α x)]
    (b : ℝ) (H : Obs ι) (E : ι → ℝ) (U : unitary (Obs ι))

theorem litG_sum (Q : ξ → Obs ι) :
    litG b E U (∑ x, Q x) = ∑ x, litG b E U (Q x) := by
  apply EquivLike.injective (basisChange U)
  ext i j : 2
  rw [litG_basis, map_sum, map_sum, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => (litG_basis E U (Q x) i j).symm

theorem litPreGen_sum (S : (x : ξ) → α x → Obs ι) (ρ : Obs ι) :
    litPreGen b H E U (fun i : Sigma α => S i.1 i.2) ρ =
      ∑ x, litPreGen b H E U (S x) ρ := by
  simp only [litPreGen, litQ, Fintype.sum_sigma, litG_sum, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.sum_add_distrib]

end Sum

variable {Ω : Type} [DecidableEq Ω] (Λ : Finset Ω) (q : ℕ)
    {α : ↥Λ → Type} [∀ x, Fintype (α x)]
    (F : (x : ↥Λ) → α x → LocalObs {x.val} q)
    (Φ : (Z : Finset Ω) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian)

def litScaledInteraction (b : ℝ) (Φ : (Z : Finset Ω) → LocalObs Z q) (Z : Finset Ω) :
    LocalObs Z q := litScaledH b (Φ Z)

omit [DecidableEq Ω] in
include hΦ in
theorem litScaledInteraction_hermitian (b : ℝ) (Z : Finset Ω) :
    (litScaledInteraction q b Φ Z).IsHermitian :=
  litScaledH_hermitian _ (hΦ Z) _

theorem litScaledInteraction_box (b : ℝ) :
    boxHamiltonian Λ q (litScaledInteraction q b Φ) = litScaledH b (boxHamiltonian Λ q Φ) := by
  simp only [boxHamiltonian, litScaledInteraction, litScaledH, map_smul, Finset.smul_sum]

def litInputs (i : Sigma α) : LocalObs Λ q := siteInputs (Finset.Subset.refl Λ) q F i.1 i.2

include hΦ in
theorem litSampler_identification {b : ℝ} (hb : 0 < b) :
    let H := boxHamiltonian Λ q Φ
    let hH := boxHamiltonian_hermitian Λ q Φ hΦ
    let K := boxHamiltonian Λ q (litScaledInteraction q b Φ)
    let hK := boxHamiltonian_hermitian Λ q _ (litScaledInteraction_hermitian q Φ hΦ b)
    NormedSpace.exp ((-(litBeta : ℂ)) • K) = NormedSpace.exp ((-(b : ℂ)) • H) ∧
    ∀ ρ, litPreGen b H hH.eigenvalues hH.eigenvectorUnitary (litInputs Λ q F) ρ =
      (litRate : ℂ) • lindbladPreSum (Finset.Subset.refl Λ) q litBeta litKappa litKappa_pos
        K hK F ρ := by
  dsimp only
  constructor
  · rw [litScaledInteraction_box, litScaledH_exp]
  intro ρ
  unfold litInputs
  rw [litPreGen_sum, lindbladPreSum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [litPreGen_eq_timePreGen hb _ (boxHamiltonian_hermitian Λ q Φ hΦ) _ _ (box_diagonal _ (boxHamiltonian_hermitian Λ q Φ hΦ))]
  simp only [litScaledInteraction_box]

end StationaryStates.Common
