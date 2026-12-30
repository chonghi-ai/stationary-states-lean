import StationaryStates.Common.UcpTwirlSpan

/-! B v4 Lemma A.1. The external factor is arbitrary and may be
entangled with the internal one. The bound is independent of dimension. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.L2Operator

theorem commutator_norm_bound {ι : Type} [Fintype ι] [DecidableEq ι] (S B : Obs ι) :
    ‖S * B - B * S‖ ≤ 2 * ‖S‖ * ‖B‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

variable {Ω : Type} [DecidableEq Ω] {Λ Y Z Z₁ Z₂ : Finset Ω} {q : ℕ}

theorem twirl_region_commute (h : Λ ⊆ Y) (g : Z ⊆ Y) (h₁ : Z₁ ⊆ Λ)
    (hz : Z₁ ⊆ Z) (hd : Disjoint Λ (Z \ Z₁)) (S : LocalObs Λ q)
    (hs : ∀ A, Commute S (regionEmbed h₁ q A)) (B : LocalObs Z q) :
    Commute (regionEmbed h q S) (regionEmbed g q B) := by
  rw [Matrix.matrix_eq_sum_single B, map_sum]
  refine Commute.sum_right _ _ _ fun i _ => ?_
  rw [map_sum]
  refine Commute.sum_right _ _ _ fun j _ => ?_
  rw [single_region_split hz Finset.sdiff_subset rfl q i j, map_mul,
    regionEmbed_trans, regionEmbed_trans]
  apply Commute.mul_right
  · rw [← regionEmbed_trans h₁ h]
    exact (hs _).map _
  · exact regionEmbed_commute h _ hd S _

theorem twirl_region_bound (hq : 1 ≤ q) (h : Λ ⊆ Y) (g : Z ⊆ Y) (h₁ : Z₁ ⊆ Λ)
    (hz : Z₁ ⊆ Z) (hd : Disjoint Λ (Z \ Z₁)) (T : LocalObs Λ q) {δ : ℝ}
    (hc : ∀ A, ‖T * regionEmbed h₁ q A - regionEmbed h₁ q A * T‖ ≤ δ * ‖A‖)
    (B : LocalObs Z q) :
    ‖regionEmbed h q T * regionEmbed g q B - regionEmbed g q B * regionEmbed h q T‖ ≤
      2 * δ * ‖B‖ := by
  letI : NeZero q := ⟨by omega⟩
  obtain ⟨S,hs,hm⟩ := matrix_twirl (regionEmbed h₁ q) T δ hc
  have he := (twirl_region_commute h g h₁ hz hd S hm B).eq
  have hb := commutator_norm_bound (regionEmbed h q (T-S)) (regionEmbed g q B)
  rw [regionEmbed_norm h hq, regionEmbed_norm g hq, map_sub, Matrix.sub_mul, Matrix.mul_sub,
    he, sub_sub_sub_cancel_right] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
    (norm_nonneg _))

theorem lemmaA1 (hq : 1 ≤ q) (h : Λ ⊆ Y) (g : Z₁ ∪ Z₂ ⊆ Y) (h₁ : Z₁ ⊆ Λ)
    (hd : Disjoint Z₂ Λ) (T : LocalObs Λ q) {δ : ℝ}
    (hc : ∀ A, ‖T * regionEmbed h₁ q A - regionEmbed h₁ q A * T‖ ≤ δ * ‖A‖)
    (B : LocalObs (Z₁ ∪ Z₂) q) :
    ‖regionEmbed h q T * regionEmbed g q B - regionEmbed g q B * regionEmbed h q T‖ ≤
      2 * δ * ‖B‖ :=
  twirl_region_bound hq h g h₁ Finset.subset_union_left
    (hd.symm.mono_right fun _ hx =>
      (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2)
    T hc B

end StationaryStates.Common
