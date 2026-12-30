import StationaryStates.Common.OuterTrace

/-! Single-site data in Λ. All outer maps use the extension of HΛ,
even when the interaction also specifies terms on Y outside Λ. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.Elementwise

variable {Ω α : Type} [DecidableEq Ω] [Fintype α] {Λ Y : Finset Ω} {x : Ω}

/-- The three maps, including the clock difference, on both sides of the trace pairing. -/
theorem site_outer_support (h : Λ ⊆ Y) (hx : x ∈ Λ) (q : ℕ) (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset Ω) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : α → LocalObs {x} q) (t θ : ℝ) :
    let H := boxHamiltonian Λ q Φ
    let hH : H.IsHermitian := boxHamiltonian_hermitian Λ q Φ hΦ
    let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F a)
    let i := regionEmbed h q
    let g : Y \ Λ ⊆ Y := Finset.sdiff_subset
    let j := regionEmbed g q
    let L := timeGen β κ hκ H hH S
    let P := timePreGen β κ hκ H hH S
    let M := timeGen β κ hκ (i H) (regionEmbed_hermitian h q H hH) (fun a => i (S a))
    let D := timePreGen β κ hκ (i H) (regionEmbed_hermitian h q H hH) (fun a => i (S a))
    let E := opExp t M
    let U := opExp t D
    let G := opExp θ M - LinearMap.id
    let V := opExp θ D - LinearMap.id
    (∀ A, M (i A) = i (L A)) ∧
    (∀ C B, M (C * j B) = M C * j B) ∧
    (∀ B, M (j B) = 0) ∧
    (∀ R, partialTrace h q (D R) = P (partialTrace h q R)) ∧
    (∀ R, partialTrace g q (D R) = 0) ∧
    (∀ A, E (i A) = i (opExp t L A)) ∧
    (∀ C B, E (C * j B) = E C * j B) ∧
    (∀ B, E (j B) = j B) ∧
    (∀ R, partialTrace h q (U R) = opExp t P (partialTrace h q R)) ∧
    (∀ R, partialTrace g q (U R) = partialTrace g q R) ∧
    (∀ A, G (i A) = i (opExp θ L A - A)) ∧
    (∀ C B, G (C * j B) = G C * j B) ∧
    (∀ B, G (j B) = 0) ∧
    (∀ R, partialTrace h q (V R) = opExp θ P (partialTrace h q R) - partialTrace h q R) ∧
    ∀ R, partialTrace g q (V R) = 0 := by
  intro H hH S i g j L P M D E U G V
  have hd : Disjoint Λ (Y \ Λ) := Finset.disjoint_sdiff
  exact ⟨timeGen_inside h q β κ hκ H hH S,
    timeGen_mul_disjoint h q β κ hκ H hH S g hd,
    timeGen_disjoint h q β κ hκ H hH S g hd,
    partialTrace_timePreGen h q β κ hκ H hH S,
    partialTrace_timePreGen_disjoint h q β κ hκ H hH S g hd,
    clockUpdate_inside h q β κ hκ H hH S t,
    clockUpdate_mul_disjoint h q β κ hκ H hH S t g hd,
    clockUpdate_disjoint h q β κ hκ H hH S t g hd,
    partialTrace_clockPreUpdate h q β κ hκ H hH S t,
    partialTrace_clockPreUpdate_disjoint h q β κ hκ H hH S t g hd,
    clockDiff_inside h q β κ hκ H hH S θ,
    clockDiff_mul_disjoint h q β κ hκ H hH S θ g hd,
    clockDiff_disjoint h q β κ hκ H hH S θ g hd,
    partialTrace_clockPreDiff h q β κ hκ H hH S θ,
    partialTrace_clockPreDiff_disjoint h q β κ hκ H hH S θ g hd⟩

end StationaryStates.Common
