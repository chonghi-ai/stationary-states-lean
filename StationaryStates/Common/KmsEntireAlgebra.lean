import StationaryStates.Common.KmsEntireEquiv

/-! A L320–325. The entire elements form a unital star subalgebra
invariant under real time, dense by the Gaussian approximation. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {E : Type} [CStarAlgebra E] {τ : E → ℝ → E} (h : ThermalAction τ)

def EntireElement (τ : E → ℝ → E) (A : E) : Prop :=
  ∃ F : ℂ → E, Differentiable ℂ F ∧ ∀ t : ℝ, τ A t = F t

theorem entire_star {F : ℂ → E} (hf : Differentiable ℂ F) :
    Differentiable ℂ (fun z : ℂ => star (F (star z))) := by
  have ht : Tendsto (star : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_star.tendsto (0 : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact star_ne_zero.mpr hz
  intro z
  suffices h' : HasDerivAt (fun w : ℂ => star (F (star w)))
      (star (deriv F (star z))) z from h'.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (hf (star z)).hasDerivAt).comp ht
  simpa only [Function.comp_def, star_smul, star_inv₀, star_star, star_sub, star_add] using hd.star

def ThermalAction.entireAlgebra (h : ThermalAction τ) : StarSubalgebra ℂ E where
  carrier := {A | EntireElement τ A}
  add_mem' := by
    rintro A B ⟨F, hf, hf'⟩ ⟨G, hg, hg'⟩
    refine ⟨fun z => F z + G z, hf.add hg, fun t => ?_⟩
    obtain ⟨L, hL⟩ := h.linear t
    rw [← hL, map_add, hL, hL, hf', hg']
  mul_mem' := by
    rintro A B ⟨F, hf, hf'⟩ ⟨G, hg, hg'⟩
    refine ⟨fun z => F z * G z, hf.mul hg, fun t => ?_⟩
    obtain ⟨U, hU⟩ := h.2.2.2.2 t
    rw [← hU, map_mul, hU, hU, hf', hg']
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => algebraMap ℂ E c, differentiable_const _, fun t => ?_⟩
    obtain ⟨U, hU⟩ := h.2.2.2.2 t
    rw [← hU]
    exact U.toAlgEquiv.commutes c
  star_mem' := by
    rintro A ⟨F, hf, hf'⟩
    refine ⟨_, entire_star hf, fun t => ?_⟩
    obtain ⟨U, hU⟩ := h.2.2.2.2 t
    rw [← hU, map_star, hU, hf', Complex.star_def, Complex.conj_ofReal]

theorem ThermalAction.entireAlgebra_invariant (h : ThermalAction τ)
    {A : E} (hA : A ∈ h.entireAlgebra) (s : ℝ) : τ A s ∈ h.entireAlgebra := by
  obtain ⟨F, hf, hf'⟩ := hA
  refine ⟨fun z => F (z + s), hf.comp (differentiable_id.add_const _), fun t => ?_⟩
  rw [← h.2.2.2.1, hf', Complex.ofReal_add]

theorem ThermalAction.entireAlgebra_dense (h : ThermalAction τ) :
    Dense (h.entireAlgebra : Set E) := by
  intro A
  refine mem_closure_of_tendsto (flowFilter_approx h A) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  exact ⟨_, entireOrbit_differentiable h hκ A, fun t => (entireOrbit_real h hκ A t).symm⟩

end StationaryStates.Common
