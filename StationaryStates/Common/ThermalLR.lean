import StationaryStates.Common.QuasiInclusion
import StationaryStates.Common.ThermalGroup

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q]
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    {X D D' : Finset (Fin d → ℤ)}
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S)
    (ht : SiteStrength Φ S)

/-- The original finite exponential viewed in the quasi-local completion. -/
def localTau (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hX : X ⊆ D) (t : ℝ) (A : LocalObs X q) : QuasiLocal d q :=
  regionToAmbient (quasiInclusion d q) D
    (boxEvolution (boxHamiltonian D q Φ) t (regionEmbed hX q A))

/-- Both alternatives in B Proposition 3.1. Taking every integral distance
lower bound handles the empty newly-added set as well. -/
def fullLR (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (C μ v : ℝ) : Prop :=
  ∀ {X D : Finset (Fin d → ℤ)} (hX : X ⊆ D) (i : ℕ) (t : ℝ) (A : LocalObs X q),
    let M := C * (X.card:ℝ) * ‖A‖ * Real.exp (μ * (v*|t| - i))
    (∀ D' (h : D ⊆ D'), (∀ z ∈ D' \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) →
       ‖localTau Φ (hX.trans h) t A - localTau Φ hX t A‖ ≤ M) ∧
    ((∀ z ∉ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) →
       ‖thermalLimit (quasiInclusion d q) Φ (regionToAmbient (quasiInclusion d q) X A) t -
        localTau Φ hX t A‖ ≤ M)

include hΦ hr hR hs ht in
theorem thermal_fullLR : fullLR Φ (2 * Real.exp R) 1 (propagationSpeed d R S) := by
  intro X D hX i t A M
  simp only [M,one_mul]
  constructor
  · intro D' h hz
    unfold localTau
    rw [← thermalFinite_local (quasiInclusion d q) quasiInclusion_comp Φ (hX.trans h),
      ← thermalFinite_local (quasiInclusion d q) quasiInclusion_comp Φ hX, ← dist_eq_norm]
    exact thermalFinite_compare _ quasiInclusion_norm quasiInclusion_comp Φ hΦ
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) R hr hR S hs ht hX h i hz t A
  · intro hz
    exact thermal_LR (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
      Φ hΦ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) R hr hR S hs ht hX i hz t A

include hΦ hr hR in
theorem translated_fullLR (htr : InteractionTranslates Φ) :
    ∃ C μ v : ℝ, 0 < C ∧ 0 < μ ∧ 0 < v ∧ fullLR Φ C μ v := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  exact ⟨2 * Real.exp R, 1, propagationSpeed d R S, by positivity, zero_lt_one,
    propagationSpeed_pos d R S hs, thermal_fullLR Φ hΦ R hr hR S hs ht⟩

end StationaryStates.Common
