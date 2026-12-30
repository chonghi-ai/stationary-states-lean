import StationaryStates.Common.BoxSupport

/-! One term of the finite sum. The Hamiltonian belongs to its own support X. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {Ω α : Type} [DecidableEq Ω] [Fintype α] {X Y : Finset Ω} {x : Ω}
variable (h : X ⊆ Y) (hx : x ∈ X) (q : ℕ) (β κ : ℝ) (hκ : 0 < κ)
variable (Φ : (Z : Finset Ω) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
variable (F : α → LocalObs {x} q)

def outerSiteGen : LocalObs Y q →ₗ[ℂ] LocalObs Y q :=
  let H := boxHamiltonian X q Φ
  let hH := boxHamiltonian_hermitian X q Φ hΦ
  let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F a)
  timeGen β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
    (fun a => regionEmbed h q (S a))

def outerSiteClock (θ : ℝ) : LocalObs Y q →ₗ[ℂ] LocalObs Y q :=
  opExp θ (outerSiteGen h hx q β κ hκ Φ hΦ F) - LinearMap.id

theorem outerSiteGen_supported :
    let M := outerSiteGen h hx q β κ hκ Φ hΦ F
    BoxSupported h M ∧ M 1 = 0 := by
  let H := boxHamiltonian X q Φ
  have hH := boxHamiltonian_hermitian X q Φ hΦ
  let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F a)
  refine ⟨⟨fun A => ⟨_, timeGen_inside h q β κ hκ H hH S A⟩, ?_⟩, timeGen_one β κ hκ
    (regionEmbed h q H) (regionEmbed_hermitian h q H hH) (fun a => regionEmbed h q (S a))⟩
  intro A B
  exact timeGen_mul_disjoint h q β κ hκ H hH S Finset.sdiff_subset Finset.disjoint_sdiff
    (regionEmbed h q A) B

theorem outerSiteClock_supported (θ : ℝ) :
    let M := outerSiteClock h hx q β κ hκ Φ hΦ F θ
    BoxSupported h M ∧ M 1 = 0 := by
  let H := boxHamiltonian X q Φ
  have hH := boxHamiltonian_hermitian X q Φ hΦ
  let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F a)
  refine ⟨⟨fun A => ⟨_, clockDiff_inside h q β κ hκ H hH S θ A⟩, ?_⟩,
    clockDiff_one β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) θ⟩
  intro A B
  exact clockDiff_mul_disjoint h q β κ hκ H hH S θ Finset.sdiff_subset Finset.disjoint_sdiff
    (regionEmbed h q A) B

end StationaryStates.Common
