import StationaryStates.Common.OrbitPreFaithful
import StationaryStates.Common.KmsGaussian

/-! The entropy production is linear in the observable-side generator.
A nonnegative production at each site controls the sum on every subset. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L P : Obs ι →ₗ[ℂ] Obs ι} (σ γ : Density ι)

def observableRate (L : Obs ι →ₗ[ℂ] Obs ι) (σ γ : Density ι) : ℝ :=
  -(σ.mat * L (entropyX σ.mat γ.mat)).trace.re

theorem observableRate_dual (hd : IsTraceDual L P) :
    observableRate L σ γ = entropyProduction P σ (entropyX σ.mat γ.mat) :=
  (entropyProduction_dual L P hd σ _).symm

variable {X : Type} (s : Finset X) (J : X → Obs ι →ₗ[ℂ] Obs ι)

theorem observableRate_sum :
    observableRate (∑ x ∈ s, J x) σ γ = ∑ x ∈ s, observableRate (J x) σ γ := by
  simp only [observableRate,LinearMap.sum_apply,Matrix.mul_sum,Matrix.trace_sum,
    Complex.re_sum,Finset.sum_neg_distrib]

omit [DecidableEq ι] in
theorem traceDual_sum_exists
    (h : ∀ x ∈ s, ∃ P, IsTraceDual (J x) P ∧ P γ.mat = 0) :
    ∃ P, IsTraceDual (∑ x ∈ s, J x) P ∧ P γ.mat = 0 := by
  have he : ∀ x : ↥s, ∃ P, IsTraceDual (J x.val) P ∧ P γ.mat = 0 :=
    fun x => h _ x.property
  choose P hp using he
  rw [Finset.sum_subtype s (fun x => (Iff.rfl : x ∈ s ↔ x ∈ s))]
  exact ⟨∑ x, P x,sumMap_dual _ P (fun x => (hp x).1),sumMap_kill P _ (fun x => (hp x).2)⟩

def BoxDissipation {d q : ℕ} (T : FiniteSystem d q) (γ : BoxEquilibrium d q) : Prop :=
  ∀ n, let Y := latticeBox d n
    ∀ x ∈ Y, (∃ P, IsTraceDual (T Y Y x) P ∧ P (γ n).mat = 0) ∧
      ∀ σ : Density (Config Y q), σ.mat.PosDef → 0 ≤ observableRate (T Y Y x) σ (γ n)

end StationaryStates.Common
