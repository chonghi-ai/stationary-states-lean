import StationaryStates.Common.KmsEntireHalf
import StationaryStates.Common.AmbientGeneration
import StationaryStates.Common.OrbitLindbladTests

/-! A §6 Step 3, with the physical observables and the all-site (hk) tests.
For a state and self-adjoint generating couplings these tests characterize
the KMS condition on a dense invariant star subalgebra. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {α : Type} {β κ : ℝ}
    {τ : QuasiLocal d q → ℝ → QuasiLocal d q} {ω : QuasiLocal d q →L[ℂ] ℂ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q}
    {F : (x : Fin d → ℤ) → α → LocalObs {x} q}

theorem DenseKMS.of_kmsDomain_dense (h : ThermalAction τ) (hω : QuasiState ω)
    (hd : Dense (h.kmsDomain β ω : Set (QuasiLocal d q))) : DenseKMS β τ ω := by
  refine ⟨hω, h.kmsDomain β ω, hd, fun _ hb => h.kmsDomain_invariant hb, ?_⟩
  intro B hb
  obtain ⟨G, hg, hr, he⟩ := hb.1
  have hz : G 0 = B := by simpa only [Complex.ofReal_zero, h.2.2.1] using (hr 0).symm
  refine ⟨G, hg, hr, fun C _ => ?_⟩
  simpa only [zero_add, hz] using he 0 C

theorem EntireKMS.defect (hω : EntireKMS β τ ω) (h : ThermalAction τ)
    (hκ : 0 < κ) (Y : QuasiLocal d q) (r : ℝ) (C : QuasiLocal d q) :
    ω (C * flowFilter τ (defectKernel β κ r) Y) =
      ω (flowFilter τ (defectKernel (-β) κ r) Y * C) := by
  let G := entireOrbit τ (defectWidth κ) Y
  let u := (r : ℂ) + ((-β/2 : ℝ) : ℂ) * Complex.I
  have hg := entireOrbit_differentiable h (defectWidth_pos hκ) Y
  have hr (s : ℝ) : τ (flowFilter τ (fKernel 0 (defectWidth κ)) Y) s = G s :=
    (entireOrbit_real h (defectWidth_pos hκ) Y s).symm
  have he := hω.2 C (fun z => G (u + z)) (hg.comp ((differentiable_const u).add
    differentiable_id)) (by
      intro t
      dsimp only
      rw [add_zero]
      exact entireOrbit_translate h hg hr u t)
  have hu : u + (β : ℂ) * Complex.I = (r : ℂ) + ((β/2 : ℝ) : ℂ) * Complex.I := by
    unfold u
    push_cast
    ring
  rw [defectKernel_entire, defectKernel_entire]
  simpa only [hu, add_zero] using he

theorem QuasiHalfShift.denseKMS (hh : QuasiHalfShift β κ Φ F ω)
    (hω : QuasiState ω) (hκ : 0 < κ) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (htr : InteractionTranslates Φ)
    (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤) :
    DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ω := by
  have h := thermalAction_lattice Φ hΦ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) R hr hR htr
  refine DenseKMS.of_kmsDomain_dense h hω (ambientSpin_generates F hgen _ (fun x a => ?_))
  have hs : star (ambientSpin F x a) = ambientSpin F x a := by
    rw [ambientSpin, ← map_star, Matrix.star_eq_conjTranspose, (hF x a).eq]
  exact kmsDomain_closure_of_half h hκ _ hs (hh x a)

theorem DenseKMS.quasiHalfShift (hω : DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ω)
    (hκ : 0 < κ) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (htr : InteractionTranslates Φ) :
    QuasiHalfShift β κ Φ F ω := by
  have h := thermalAction_lattice Φ hΦ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) R hr hR htr
  exact fun x a r C => ((denseKMS_iff_entireKMS h).mp hω).defect h hκ (ambientSpin F x a) r C

theorem quasiHalfShift_iff_denseKMS (hω : QuasiState ω) (hκ : 0 < κ)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R)
    (htr : InteractionTranslates Φ) (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤) :
    QuasiHalfShift β κ Φ F ω ↔ DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ω :=
  ⟨fun hh => hh.denseKMS hω hκ hΦ R hr hR htr hF hgen,
   fun hd => hd.quasiHalfShift hκ hΦ R hr hR htr⟩

end StationaryStates.Common
