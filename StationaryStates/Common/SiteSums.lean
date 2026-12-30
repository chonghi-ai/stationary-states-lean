import StationaryStates.Batch17

/-! Embed the inputs for x in the selected set I into a single fixed box Λ.
The number of input operators may depend on x. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {Ω : Type} [DecidableEq Ω] {Λ I : Finset Ω} (hI : I ⊆ Λ) (q : ℕ)
variable (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs Λ q) (hH : H.IsHermitian)
variable {α : ↥I → Type} [∀ x, Fintype (α x)]
variable (F : (x : ↥I) → α x → LocalObs {x.val} q)

omit [∀ x, Fintype (α x)] in
def siteInputs (x : ↥I) (a : α x) : LocalObs Λ q :=
  regionEmbed (Finset.singleton_subset_iff.mpr (hI x.property)) q (F x a)

omit [∀ x, Fintype (α x)] in
theorem siteInputs_hermitian (hF : ∀ x a, (F x a).IsHermitian) (x : ↥I) (a : α x) :
    (siteInputs hI q F x a).IsHermitian :=
  boxSite_hermitian (hI x.property) q (F x) (hF x) a

def lindbladSum : LocalObs Λ q →ₗ[ℂ] LocalObs Λ q :=
  ∑ x : ↥I, timeGen β κ hκ H hH (siteInputs hI q F x)

def lindbladPreSum : LocalObs Λ q →ₗ[ℂ] LocalObs Λ q :=
  ∑ x : ↥I, timePreGen β κ hκ H hH (siteInputs hI q F x)

/-- The exponential is taken separately at each selected site. -/
def clockSum (θ : ℝ) : LocalObs Λ q →ₗ[ℂ] LocalObs Λ q :=
  ∑ x : ↥I, clockDiff β κ hκ H hH (siteInputs hI q F x) θ

def clockPreSum (θ : ℝ) : LocalObs Λ q →ₗ[ℂ] LocalObs Λ q :=
  ∑ x : ↥I, clockPreDiff β κ hκ H hH (siteInputs hI q F x) θ

theorem lindbladSum_apply (A ρ : LocalObs Λ q) :
    lindbladSum hI q β κ hκ H hH F A =
      ∑ x : ↥I, timeGen β κ hκ H hH (siteInputs hI q F x) A ∧
    lindbladPreSum hI q β κ hκ H hH F ρ =
      ∑ x : ↥I, timePreGen β κ hκ H hH (siteInputs hI q F x) ρ := by
  simp only [lindbladSum, lindbladPreSum, LinearMap.sum_apply, and_self]

theorem clockSum_apply (θ : ℝ) (A ρ : LocalObs Λ q) :
    clockSum hI q β κ hκ H hH F θ A =
      ∑ x : ↥I, (opExp θ (timeGen β κ hκ H hH (siteInputs hI q F x)) A - A) ∧
    clockPreSum hI q β κ hκ H hH F θ ρ =
      ∑ x : ↥I, (opExp θ (timePreGen β κ hκ H hH (siteInputs hI q F x)) ρ - ρ) := by
  simp only [clockSum, clockPreSum, clockDiff, clockPreDiff, clockUpdate, clockPreUpdate,
    LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, and_self]

end StationaryStates.Common
