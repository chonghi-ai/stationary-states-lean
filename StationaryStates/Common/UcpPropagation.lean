import StationaryStates.Common.UcpPropagationFinite

/-! A v5 Lemma 7.1 and B v4 L1523 on the full ambient C*-algebra.
The union of the input, test and all generator supports supplies the
common invariant local algebra. No box size or overlap bound is assumed. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hq : 1 ≤ q) {X Y : Finset (Fin d → ℤ)} {Q : E →L[ℂ] E}
    (I : Finset (Fin d → ℤ)) (m : ℕ) (F : ↥I → E →L[ℂ] E)
    (hF : ∀ i, AmbientSupported ι (ballSupport I m i) (F i))
    (hg : ∀ i, AmbientUCPGenerator (F i)) (M₀ : ℝ) (hM : ∀ i, ‖F i‖ ≤ M₀)
    (hQ : AmbientSupported ι X Q) (h1 : Q 1 = 0) (A : LocalObs Y q)
    (s : ℝ) (hs : 0 ≤ s) (k : ℕ) (hk : 1 ≤ k)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, 2 * (m : ℝ) * ((k-1 : ℕ) : ℝ) < dist x y)

include hiso hcomp hq hF hg hM hQ h1 hs hk hsep

theorem ambient_propagation :
    ‖Q (ambientExp (∑ i : ↥I, F i) s (regionToAmbient ι Y A))‖ ≤
      ‖Q‖ * ‖regionToAmbient ι Y A‖ * (nearIndices Finset.univ (ballSupport I m) X).card *
      (4 * (m : ℝ) + 1)^(d*(k-1)) * (M₀*s)^k / (k.factorial : ℝ) := by
  let W := X ∪ Y ∪ Finset.univ.biUnion (ballSupport I m)
  have hX : X ⊆ W := fun _ h => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h)))
  have hY : Y ⊆ W := fun _ h => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h)))
  have hD (i : ↥I) : ballSupport I m i ⊆ W := fun _ h =>
    Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))
  obtain ⟨K,hK,eK⟩ := ambientSupported_restrict ι hiso hcomp hq hX hQ
  choose L hL eL using fun i => ambientSupported_restrict ι hiso hcomp hq (hD i) (hF i)
  rw [← regionToAmbient_comp ι hcomp hY]
  have hb := ambient_restriction_propagation (regionToAmbient ι W)
    (regionToAmbient_norm ι hiso hq W) I m hD F L hL eL hg hK eK h1 hY A (max 0 M₀) s
    (le_max_left _ _) (fun i => (hM i).trans (le_max_right _ _)) hs k hk hsep
  rcases (nearIndices Finset.univ (ballSupport I m) X).eq_empty_or_nonempty with hn | ⟨i,_⟩
  · simpa only [hn, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div] using hb
  · rwa [max_eq_right ((norm_nonneg _).trans (hM i))] at hb

theorem ambient_propagation_ball (hM₀ : 0 ≤ M₀) (y : Fin d → ℤ) (hX : X ⊆ latticeBall m y) :
    ‖Q (ambientExp (∑ i : ↥I, F i) s (regionToAmbient ι Y A))‖ ≤
      ‖Q‖ * ‖regionToAmbient ι Y A‖ *
      ((4 * (m : ℝ) + 1)^d * M₀ * s)^k / (k.factorial : ℝ) := by
  refine (ambient_propagation ι hiso hcomp hq I m F hF hg M₀ hM hQ h1 A s hs k hk hsep).trans ?_
  exact absorb_near_card _ M₀ s d m _ k (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    hM₀ hs hk (near_card_le_double I m hX)

end StationaryStates.Common
