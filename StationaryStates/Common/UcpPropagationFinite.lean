import StationaryStates.Common.UcpSubsum

/-! A v5 L852–880. Use any common invariant region. The only contractivity
input is unital complete positivity of the individual flows. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E]
    {d q : ℕ} {W X Y : Finset (Fin d → ℤ)} {hX : X ⊆ W}
    (j : LocalObs W q →⋆ₐ[ℂ] E) (hj : ∀ A, ‖j A‖ = ‖A‖)
    (I : Finset (Fin d → ℤ)) (m : ℕ) (hD : ∀ i : ↥I, ballSupport I m i ⊆ W)
    (F : ↥I → E →L[ℂ] E) (L : ↥I → LocalObs W q →ₗ[ℂ] LocalObs W q)
    (hL : ∀ i, BoxSupported (hD i) (L i))
    (he : ∀ i A, F i (j A) = j (L i A)) (hg : ∀ i, AmbientUCPGenerator (F i))
    {Q : E →L[ℂ] E} {K : LocalObs W q →ₗ[ℂ] LocalObs W q}
    (hK : BoxSupported hX K) (eK : ∀ A, Q (j A) = j (K A)) (h1 : Q 1 = 0)

include hj hD hL he hg hK eK h1 in
theorem ambient_restriction_propagation (hY : Y ⊆ W) (A : LocalObs Y q)
    (M₀ s : ℝ) (hM₀ : 0 ≤ M₀) (hM : ∀ i, ‖F i‖ ≤ M₀)
    (hs : 0 ≤ s) (k : ℕ) (hk : 1 ≤ k)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, 2 * (m : ℝ) * ((k-1 : ℕ) : ℝ) < dist x y) :
    ‖Q (ambientExp (∑ i : ↥I, F i) s (j (regionEmbed hY q A)))‖ ≤
      ‖Q‖ * ‖j (regionEmbed hY q A)‖ * (nearIndices Finset.univ (ballSupport I m) X).card *
      (4 * (m : ℝ) + 1)^(d*(k-1)) * (M₀*s)^k / (k.factorial : ℝ) := by
  have hB := restriction_sum_contract j hj F L he hg
  have hfin := lattice_propagation I m hD L hL
    (fun i => ambient_restriction_kill hj (he i) (hg i).one) hY A M₀ s hM₀
    (fun i => (ambient_restriction_norm hj (he i)).trans (hM i))
    (fun _ ht => hB Finset.univ ht.1)
    (fun i _ ht => hB (Finset.univ.filter fun z =>
      Disjoint (ballSupport I m i) (ballSupport I m z)) ht.1) hK
    (ambient_restriction_kill hj eK h1) hs
    (fun _ ht => hB (Finset.univ.filter fun z => Disjoint X (ballSupport I m z)) ht.1)
    k hk hsep
  rw [ambient_intertwine_sum j F L he, eK, hj, hj]
  refine hfin.trans ?_
  gcongr
  exact ambient_restriction_norm hj eK

end StationaryStates.Common
