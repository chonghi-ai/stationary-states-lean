import StationaryStates.Common.KmsEntireDense

/-! A L816–823. The KMS identity propagates from two entire orbits to
their product by moving the right factor first. Requiring the same property
for the adjoint yields an invariant unital star algebra. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {E : Type} [CStarAlgebra E] {τ : E → ℝ → E} (h : ThermalAction τ)

variable {β : ℝ} {ω : E →L[ℂ] ℂ} {A B : E}

def KMSVector (β : ℝ) (τ : E → ℝ → E) (ω : E →L[ℂ] ℂ) (A : E) : Prop :=
  ∃ F : ℂ → E, Differentiable ℂ F ∧ (∀ t : ℝ, τ A t = F t) ∧
    ∀ (z : ℂ) (C : E), ω (C * F (z + (β : ℂ) * Complex.I)) = ω (F z * C)

theorem KMSVector.add (ha : KMSVector β τ ω A) (hb : KMSVector β τ ω B)
    (h : ThermalAction τ) : KMSVector β τ ω (A + B) := by
  obtain ⟨F, hf, hf', ef⟩ := ha
  obtain ⟨G, hg, hg', eg⟩ := hb
  refine ⟨fun z => F z + G z, hf.add hg, fun t => ?_, fun z C => ?_⟩
  · obtain ⟨L, hL⟩ := h.linear t
    rw [← hL, map_add, hL, hL, hf', hg']
  · rw [mul_add, map_add, add_mul, map_add, ef, eg]

theorem KMSVector.mul (ha : KMSVector β τ ω A) (hb : KMSVector β τ ω B)
    (h : ThermalAction τ) : KMSVector β τ ω (A * B) := by
  obtain ⟨F, hf, hf', ef⟩ := ha
  obtain ⟨G, hg, hg', eg⟩ := hb
  refine ⟨fun z => F z * G z, hf.mul hg, fun t => ?_, fun z C => ?_⟩
  · obtain ⟨U, hU⟩ := h.2.2.2.2 t
    rw [← hU, map_mul, hU, hU, hf', hg']
  · rw [← mul_assoc, eg, ← mul_assoc, ef, mul_assoc]

theorem KMSVector.translate (ha : KMSVector β τ ω A) (h : ThermalAction τ) (s : ℝ) :
    KMSVector β τ ω (τ A s) := by
  obtain ⟨F, hf, hr, he⟩ := ha
  refine ⟨fun z => F (z + s), hf.comp (differentiable_id.add_const _), fun t => ?_,
    fun z C => ?_⟩
  · rw [← h.2.2.2.1, hr, Complex.ofReal_add]
  · dsimp only
    rw [add_right_comm, he]

include h in
theorem kmsVector_scalar (c : ℂ) :
    KMSVector β τ ω (algebraMap ℂ E c) := by
  refine ⟨fun _ => algebraMap ℂ E c, differentiable_const _, fun t => ?_, fun _ C => ?_⟩
  · obtain ⟨U, hU⟩ := h.2.2.2.2 t
    rw [← hU]
    exact U.toAlgEquiv.commutes c
  · exact congrArg ω (Algebra.commutes c C).symm

def ThermalAction.kmsDomain (h : ThermalAction τ) (β : ℝ) (ω : E →L[ℂ] ℂ) :
    StarSubalgebra ℂ E where
  carrier := {A | KMSVector β τ ω A ∧ KMSVector β τ ω (star A)}
  add_mem' := by
    rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨ha.add hb h, by rw [star_add]; exact ha'.add hb' h⟩
  mul_mem' := by
    rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨ha.mul hb h, by rw [star_mul]; exact hb'.mul ha' h⟩
  algebraMap_mem' := by
    intro c
    exact ⟨kmsVector_scalar h c, by rw [← algebraMap_star_comm]; exact kmsVector_scalar h _⟩
  star_mem' := by
    rintro A ⟨ha, ha'⟩
    exact ⟨ha', by rw [star_star]; exact ha⟩

theorem ThermalAction.kmsDomain_invariant (h : ThermalAction τ)
    (ha : A ∈ h.kmsDomain β ω) (s : ℝ) : τ A s ∈ h.kmsDomain β ω := by
  obtain ⟨U, hU⟩ := h.2.2.2.2 s
  refine ⟨ha.1.translate h s, ?_⟩
  rw [← hU, ← map_star, hU]
  exact ha.2.translate h s

end StationaryStates.Common
