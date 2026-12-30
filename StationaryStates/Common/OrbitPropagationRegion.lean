import StationaryStates.Common.OrbitRegionClosure

/-! A Lemma 7.1 for arbitrary, including infinite or empty, supports
of the input. Separation is stated pairwise to include empty sets. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {X : Finset (Fin d → ℤ)} {Y : Set (Fin d → ℤ)}
    {Q : QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (I : Finset (Fin d → ℤ)) (m : ℕ) (F : ↥I → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (hF : ∀ i, AmbientSupported (quasiInclusion d q) (ballSupport I m i) (F i))
    (hg : ∀ i, AmbientUCPGenerator (F i)) (M₀ : ℝ) (hM : ∀ i, ‖F i‖ ≤ M₀)
    (hQ : AmbientSupported (quasiInclusion d q) X Q) (h1 : Q 1 = 0)
    {A : QuasiLocal d q} (hA : A ∈ quasiRegion q Y)
    (s : ℝ) (hs : 0 ≤ s) (k : ℕ) (hk : 1 ≤ k)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, 2 * (m : ℝ) * ((k-1 : ℕ) : ℝ) < dist x y)

theorem quasiRegion_estimate {L : QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {f : ℝ → ℝ} (hf : Continuous f) {Y : Set (Fin d → ℤ)}
    (h : ∀ D : Finset (Fin d → ℤ), (D : Set _) ⊆ Y → ∀ A,
      A ∈ Set.range (regionToAmbient (quasiInclusion d q) D) → ‖L A‖ ≤ f ‖A‖)
    {A : QuasiLocal d q} (ha : A ∈ quasiRegion q Y) : ‖L A‖ ≤ f ‖A‖ := by
  refine closure_minimal (s := (regionLocalSet q Y : Set (QuasiLocal d q)))
    (t := {B | ‖L B‖ ≤ f ‖B‖}) ?_ (isClosed_le L.continuous.norm (hf.comp continuous_norm)) ha
  rintro B ⟨D,hD,hB⟩
  exact h D hD B hB

include hF hg hM hQ h1 hA hs hk hsep

theorem lemmaA71 :
    ‖Q (ambientExp (∑ i : ↥I, F i) s A)‖ ≤
      ‖Q‖ * ‖A‖ * (nearIndices Finset.univ (ballSupport I m) X).card *
      (4 * (m : ℝ) + 1)^(d*(k-1)) * (M₀*s)^k / (k.factorial : ℝ) := by
  refine quasiRegion_estimate (L := Q.comp (ambientExp (∑ i : ↥I, F i) s))
    (f := fun a => ‖Q‖ * a * (nearIndices Finset.univ (ballSupport I m) X).card *
      (4 * (m : ℝ) + 1)^(d*(k-1)) * (M₀*s)^k / (k.factorial : ℝ))
    (by fun_prop) ?_ hA
  intro D hD B hB
  exact quasi_propagation I m F hF hg M₀ hM hQ h1 hB s hs k hk
    (fun x hx y hy => hsep x hx y (hD hy))

theorem quasiRegion_propagation_ball (hM₀ : 0 ≤ M₀) (y : Fin d → ℤ)
    (hX : X ⊆ latticeBall m y) :
    ‖Q (ambientExp (∑ i : ↥I, F i) s A)‖ ≤
      ‖Q‖ * ‖A‖ * ((4 * (m : ℝ) + 1)^d * M₀ * s)^k / (k.factorial : ℝ) := by
  refine quasiRegion_estimate (L := Q.comp (ambientExp (∑ i : ↥I, F i) s))
    (f := fun a => ‖Q‖ * a * ((4 * (m : ℝ) + 1)^d * M₀ * s)^k / (k.factorial : ℝ))
    (by fun_prop) ?_ hA
  intro D hD B hB
  exact quasi_propagation_ball I m F hF hg M₀ hM hQ h1 hB s hs k hk
    (fun x hx z hz => hsep x hx z (hD hz)) hM₀ y hX

end StationaryStates.Common
