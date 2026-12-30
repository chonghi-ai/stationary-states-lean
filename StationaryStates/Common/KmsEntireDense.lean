import StationaryStates.Common.KmsEntireShift

/-! A L320–325. The definition on a dense invariant star algebra and the
KMS identity for all entire elements are equivalent. In the forward
direction we smooth the identities on all real translates, and then pass
to the closure for each fixed smoothing parameter. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {d q : ℕ} [NeZero q] {β : ℝ} {τ : QuasiLocal d q → ℝ → QuasiLocal d q}
    {ω : QuasiLocal d q →L[ℂ] ℂ} (h : ThermalAction τ)

def DenseKMS (β : ℝ) (τ : QuasiLocal d q → ℝ → QuasiLocal d q)
    (ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  QuasiState ω ∧ ∃ D : StarSubalgebra ℂ (QuasiLocal d q),
    Dense (D : Set (QuasiLocal d q)) ∧
    (∀ B ∈ D, ∀ t : ℝ, τ B t ∈ D) ∧
    ∀ B ∈ D, ∃ F : ℂ → QuasiLocal d q,
      Differentiable ℂ F ∧ (∀ t : ℝ, τ B t = F t) ∧
      ∀ A ∈ D, ω (A * F ((β : ℂ) * Complex.I)) = ω (B * A)

theorem EntireKMS.dense (hω : EntireKMS β τ ω) (h : ThermalAction τ) :
    DenseKMS β τ ω := by
  refine ⟨hω.1, h.entireAlgebra, h.entireAlgebra_dense,
    fun _ hb t => h.entireAlgebra_invariant hb t, ?_⟩
  intro B hB
  obtain ⟨F, hf, hr⟩ := hB
  have hz : F 0 = B := by simpa only [Complex.ofReal_zero, h.2.2.1] using (hr 0).symm
  refine ⟨F, hf, hr, fun A _ => ?_⟩
  rw [hω.2 A F hf (by rw [hz]; exact hr), hz]

theorem DenseKMS.gaussian (hω : DenseKMS β τ ω) (h : ThermalAction τ) :
    GaussianKMS β τ ω := by
  obtain ⟨hs, D, hd, hτ, hD⟩ := hω
  refine ⟨hs, fun κ hκ A B => ?_⟩
  let f := h.flowFilterCLM (fKernel (4*β) κ) (fKernel_integrable _ _ hκ)
  let g := h.flowFilterCLM (fKernel 0 κ) (fKernel_integrable _ _ hκ)
  have he : Set.EqOn (fun p : QuasiLocal d q × QuasiLocal d q => ω (p.1 * f p.2))
      (fun p => ω (g p.2 * p.1)) ((D : Set _) ×ˢ (D : Set _)) := by
    rintro ⟨X, Y⟩ ⟨hx, hy⟩
    obtain ⟨F, hf, hr, _⟩ := hD Y hy
    have hz : F 0 = Y := by simpa only [Complex.ofReal_zero, h.2.2.1] using (hr 0).symm
    have hi := flowFilter_entire h hκ F hf (by rw [hz]; exact hr) β
    rw [hz] at hi
    change ω (X * flowFilter τ (fKernel (4*β) κ) Y) = ω (flowFilter τ (fKernel 0 κ) Y * X)
    rw [hi]
    refine flowFilter_pair_of_orbit h ω X Y _ (fun s => ?_) _ (fKernel_integrable _ _ hκ)
    obtain ⟨G, hg, hs', hG⟩ := hD (τ Y s) (hτ Y hy s)
    rw [← entireOrbit_translate_unique h hf hr s hg hs', hG X hx]
  exact he.closure (by fun_prop) (by fun_prop) ((hd.prod hd) (A, B))

include h in
theorem denseKMS_iff_gaussianKMS :
    DenseKMS β τ ω ↔ GaussianKMS β τ ω :=
  ⟨fun hω => hω.gaussian h, fun hω => (hω.entire h).dense h⟩

include h in
theorem denseKMS_iff_entireKMS :
    DenseKMS β τ ω ↔ EntireKMS β τ ω :=
  (denseKMS_iff_gaussianKMS h).trans (gaussianKMS_iff_entireKMS h)

end StationaryStates.Common
