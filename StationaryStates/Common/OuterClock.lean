import StationaryStates.Common.OuterLindblad
import StationaryStates.Common.SupportTransfer

/-! Right multiplication is itself an intertwiner on the full matrix space. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {Ω α : Type} [DecidableEq Ω] [Fintype α] {X Y Z : Finset Ω} (h : X ⊆ Y) (q : ℕ)
variable (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs X q) (hH : H.IsHermitian)
variable (S : α → LocalObs X q)

theorem clockUpdate_inside (t : ℝ) (A : LocalObs X q) :
    clockUpdate β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) t (regionEmbed h q A) =
    regionEmbed h q (clockUpdate β κ hκ H hH S t A) :=
  opExp_intertwine t _ _ (regionEmbed h q).toAlgHom.toLinearMap
    (timeGen_inside h q β κ hκ H hH S) A

theorem clockUpdate_mul_disjoint (t : ℝ) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (C : LocalObs Y q) (B : LocalObs Z q) :
    clockUpdate β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) t (C * regionEmbed g q B) =
    clockUpdate β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) t C * regionEmbed g q B :=
  opExp_intertwine t _ _ (LinearMap.mulRight ℂ (regionEmbed g q B))
    (fun D => timeGen_mul_disjoint h q β κ hκ H hH S g hd D B) C

theorem clockUpdate_disjoint (t : ℝ) (g : Z ⊆ Y) (hd : Disjoint X Z) (B : LocalObs Z q) :
    clockUpdate β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) t (regionEmbed g q B) = regionEmbed g q B :=
  opExp_fixed t _ _ (timeGen_disjoint h q β κ hκ H hH S g hd B)

theorem clockDiff_inside (θ : ℝ) (A : LocalObs X q) :
    clockDiff β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) θ (regionEmbed h q A) =
    regionEmbed h q (clockDiff β κ hκ H hH S θ A) := by
  rw [clockDiff, clockDiff, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.id_apply, map_sub, clockUpdate_inside]

theorem clockDiff_mul_disjoint (θ : ℝ) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (C : LocalObs Y q) (B : LocalObs Z q) :
    clockDiff β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) θ (C * regionEmbed g q B) =
    clockDiff β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) θ C * regionEmbed g q B := by
  rw [clockDiff, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.id_apply, sub_mul, clockUpdate_mul_disjoint h q β κ hκ H hH S θ g hd]

theorem clockDiff_disjoint (θ : ℝ) (g : Z ⊆ Y) (hd : Disjoint X Z) (B : LocalObs Z q) :
    clockDiff β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
      (fun a => regionEmbed h q (S a)) θ (regionEmbed g q B) = 0 := by
  rw [clockDiff, LinearMap.sub_apply, LinearMap.id_apply,
    clockUpdate_disjoint h q β κ hκ H hH S θ g hd, sub_self]

end StationaryStates.Common
