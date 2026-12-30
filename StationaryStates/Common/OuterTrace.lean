import StationaryStates.Common.OuterClock

/-! Both restrictions of the actual predual, for arbitrary input matrices. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {Ω α : Type} [DecidableEq Ω] [Fintype α] {X Y Z : Finset Ω} (h : X ⊆ Y) (q : ℕ)
variable (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs X q) (hH : H.IsHermitian)
variable (S : α → LocalObs X q)

theorem partialTrace_timePreGen (R : LocalObs Y q) :
    partialTrace h q (timePreGen β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) R) =
    timePreGen β κ hκ H hH S (partialTrace h q R) :=
  partialTrace_intertwine h _ _ _ _ (timeGen_dual β κ hκ H hH S)
    (timeGen_dual β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)))
    (timeGen_inside h q β κ hκ H hH S) R

theorem partialTrace_timePreGen_disjoint (g : Z ⊆ Y) (hd : Disjoint X Z)
    (R : LocalObs Y q) :
    partialTrace g q (timePreGen β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) R) = 0 :=
  partialTrace_kill g _ _
    (timeGen_dual β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)))
    (timeGen_disjoint h q β κ hκ H hH S g hd) R

theorem partialTrace_clockPreUpdate (t : ℝ) (R : LocalObs Y q) :
    partialTrace h q (clockPreUpdate β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) t R) =
    clockPreUpdate β κ hκ H hH S t (partialTrace h q R) :=
  partialTrace_intertwine h _ _ _ _ (clockUpdate_dual β κ hκ H hH S t)
    (clockUpdate_dual β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) t)
    (clockUpdate_inside h q β κ hκ H hH S t) R

theorem partialTrace_clockPreUpdate_disjoint (t : ℝ) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (R : LocalObs Y q) :
    partialTrace g q (clockPreUpdate β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) t R) = partialTrace g q R :=
  partialTrace_fix g _ _
    (clockUpdate_dual β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) t)
    (clockUpdate_disjoint h q β κ hκ H hH S t g hd) R

theorem partialTrace_clockPreDiff (θ : ℝ) (R : LocalObs Y q) :
    partialTrace h q (clockPreDiff β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) θ R) =
    clockPreDiff β κ hκ H hH S θ (partialTrace h q R) :=
  partialTrace_intertwine h _ _ _ _ (clockDiff_dual β κ hκ H hH S θ)
    (clockDiff_dual β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) θ)
    (clockDiff_inside h q β κ hκ H hH S θ) R

theorem partialTrace_clockPreDiff_disjoint (θ : ℝ) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (R : LocalObs Y q) :
    partialTrace g q (clockPreDiff β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) θ R) = 0 :=
  partialTrace_kill g _ _
    (clockDiff_dual β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) θ)
    (clockDiff_disjoint h q β κ hκ H hH S θ g hd) R

end StationaryStates.Common
