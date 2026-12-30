import StationaryStates.Common.UcpPropagation
import StationaryStates.Common.QuasiInclusion

/-! A v5 Lemma 7.1 and B v4 L1512–1526 on the concrete completion. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {X Y : Finset (Fin d → ℤ)}
    {Q : QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (I : Finset (Fin d → ℤ)) (m : ℕ) (F : ↥I → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (hF : ∀ i, AmbientSupported (quasiInclusion d q) (ballSupport I m i) (F i))
    (hg : ∀ i, AmbientUCPGenerator (F i)) (M₀ : ℝ) (hM : ∀ i, ‖F i‖ ≤ M₀)
    (hQ : AmbientSupported (quasiInclusion d q) X Q) (h1 : Q 1 = 0)
    {A : QuasiLocal d q} (hA : A ∈ Set.range (regionToAmbient (quasiInclusion d q) Y))
    (s : ℝ) (hs : 0 ≤ s) (k : ℕ) (hk : 1 ≤ k)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, 2 * (m : ℝ) * ((k-1 : ℕ) : ℝ) < dist x y)

include hF hg hM hQ h1 hA hs hk hsep

theorem quasi_propagation :
    ‖Q (ambientExp (∑ i : ↥I, F i) s A)‖ ≤
      ‖Q‖ * ‖A‖ * (nearIndices Finset.univ (ballSupport I m) X).card *
      (4 * (m : ℝ) + 1)^(d*(k-1)) * (M₀*s)^k / (k.factorial : ℝ) := by
  obtain ⟨B,rfl⟩ := hA
  exact ambient_propagation (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) I m F hF hg M₀ hM hQ h1 B s hs k hk hsep

theorem quasi_propagation_ball (hM₀ : 0 ≤ M₀) (y : Fin d → ℤ) (hX : X ⊆ latticeBall m y) :
    ‖Q (ambientExp (∑ i : ↥I, F i) s A)‖ ≤
      ‖Q‖ * ‖A‖ * ((4 * (m : ℝ) + 1)^d * M₀ * s)^k / (k.factorial : ℝ) := by
  obtain ⟨B,rfl⟩ := hA
  exact ambient_propagation_ball (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) I m F hF hg M₀ hM hQ h1 B s hs k hk hsep
    hM₀ y hX

end StationaryStates.Common
