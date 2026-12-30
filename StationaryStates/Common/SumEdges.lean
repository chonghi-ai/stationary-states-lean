import StationaryStates.Common.SiteSums

/-! Endpoint and singleton reductions on the same ambient box. -/
noncomputable section
namespace StationaryStates.Common

variable {Ω : Type} [DecidableEq Ω] {Λ I : Finset Ω} (hI : I ⊆ Λ) (q : ℕ)
variable (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs Λ q) (hH : H.IsHermitian)

theorem sums_empty {α : ↥(∅ : Finset Ω) → Type} [∀ y, Fintype (α y)]
    (F : (y : ↥(∅ : Finset Ω)) → α y → LocalObs {y.val} q) (θ : ℝ) :
    lindbladSum (Finset.empty_subset Λ) q β κ hκ H hH F = 0 ∧
    lindbladPreSum (Finset.empty_subset Λ) q β κ hκ H hH F = 0 ∧
    clockSum (Finset.empty_subset Λ) q β κ hκ H hH F θ = 0 ∧
    clockPreSum (Finset.empty_subset Λ) q β κ hκ H hH F θ = 0 := by
  have hz (f : ↥(∅ : Finset Ω) → LocalObs Λ q →ₗ[ℂ] LocalObs Λ q) : ∑ y, f y = 0 :=
    Finset.sum_eq_zero fun y _ => (Finset.notMem_empty y.val y.property).elim
  exact ⟨hz _, hz _, hz _, hz _⟩

theorem sums_singleton {x : Ω} (hx : x ∈ Λ)
    {α : ↥({x} : Finset Ω) → Type} [∀ y, Fintype (α y)]
    (F : (y : ↥({x} : Finset Ω)) → α y → LocalObs {y.val} q) (θ : ℝ) :
    let h := Finset.singleton_subset_iff.mpr hx
    let W := siteInputs h q F ⟨x, Finset.mem_singleton_self x⟩
    lindbladSum h q β κ hκ H hH F = timeGen β κ hκ H hH W ∧
    lindbladPreSum h q β κ hκ H hH F = timePreGen β κ hκ H hH W ∧
    clockSum h q β κ hκ H hH F θ = clockDiff β κ hκ H hH W θ ∧
    clockPreSum h q β κ hκ H hH F θ = clockPreDiff β κ hκ H hH W θ := by
  let z : ↥({x} : Finset Ω) := ⟨x, Finset.mem_singleton_self x⟩
  have hs (f : ↥({x} : Finset Ω) → LocalObs Λ q →ₗ[ℂ] LocalObs Λ q) : ∑ y, f y = f z := by
    apply Finset.sum_eq_single_of_mem z (Finset.mem_univ _)
    exact fun y _ hne => (hne (Subtype.ext (Finset.mem_singleton.mp y.property))).elim
  exact ⟨hs _, hs _, hs _, hs _⟩

theorem clockSum_zero {α : ↥I → Type} [∀ x, Fintype (α x)]
    (F : (x : ↥I) → α x → LocalObs {x.val} q) :
    clockSum hI q β κ hκ H hH F 0 = 0 ∧ clockPreSum hI q β κ hκ H hH F 0 = 0 := by
  constructor
  · exact Finset.sum_eq_zero fun x _ =>
      (clock_at_zero β κ hκ H hH (siteInputs hI q F x)).2.2.1
  · exact Finset.sum_eq_zero fun x _ =>
      (clock_at_zero β κ hκ H hH (siteInputs hI q F x)).2.2.2

end StationaryStates.Common
