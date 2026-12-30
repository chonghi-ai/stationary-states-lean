import StationaryStates.Common.RegionToAmbient

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) {X D D' : Finset (Fin d → ℤ)}

/-- Real-time Hamiltonian evolution on the whole ambient algebra, using a
finite-region Hamiltonian. -/
def thermalPhase (D : Finset (Fin d → ℤ)) (t : ℝ) : E :=
  regionToAmbient ι D (relativePhase (boxHamiltonian D q Φ) t)

def thermalFinite (D : Finset (Fin d → ℤ)) (A : E) (t : ℝ) : E :=
  thermalPhase ι Φ D t * A * thermalPhase ι Φ D (-t)

theorem thermalPhase_cancel (D : Finset (Fin d → ℤ)) (t : ℝ) :
    thermalPhase ι Φ D (-t) * thermalPhase ι Φ D t = 1 := by
  unfold thermalPhase
  rw [← map_mul, relativePhase_cancel, map_one]

include hΦ in
theorem thermalPhase_unitary (D : Finset (Fin d → ℤ)) (t : ℝ) :
    thermalPhase ι Φ D t ∈ unitary E := by
  have h := relativePhase_unitary _ (boxHamiltonian_hermitian D q Φ hΦ) t
  unfold thermalPhase
  constructor
  · rw [← map_star, ← map_mul, h.1, map_one]
  · rw [← map_star, ← map_mul, h.2, map_one]

include hΦ in
theorem thermalFinite_norm (D : Finset (Fin d → ℤ)) (A : E) (t : ℝ) :
    ‖thermalFinite ι Φ D A t‖ = ‖A‖ := by
  rw [thermalFinite, CStarRing.norm_mul_mem_unitary _ (thermalPhase_unitary ι Φ hΦ D (-t)),
    CStarRing.norm_mem_unitary_mul _ (thermalPhase_unitary ι Φ hΦ D t)]

include hΦ in
theorem thermalFinite_dist (D : Finset (Fin d → ℤ)) (A B : E) (t : ℝ) :
    dist (thermalFinite ι Φ D A t) (thermalFinite ι Φ D B t) = dist A B := by
  rw [dist_eq_norm, dist_eq_norm, ← thermalFinite_norm ι Φ hΦ D (A-B) t]
  simp only [thermalFinite, mul_sub, sub_mul]

include hcomp in
theorem thermalFinite_local (h : X ⊆ D) (A : LocalObs X q) (t : ℝ) :
    thermalFinite ι Φ D (regionToAmbient ι X A) t =
      regionToAmbient ι D (boxEvolution (boxHamiltonian D q Φ) t (regionEmbed h q A)) := by
  rw [relativePhase_evolution, map_mul, map_mul, regionToAmbient_comp ι hcomp]
  rfl

include hiso hcomp hΦ hq in
theorem thermalFinite_compare (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R)
    (S : ℝ) (hs : 0 ≤ S) (ht : SiteStrength Φ S) (hX : X ⊆ D) (h : D ⊆ D') (i : ℕ)
    (hz : ∀ z ∈ D' \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) (t : ℝ) (A : LocalObs X q) :
    dist (thermalFinite ι Φ D' (regionToAmbient ι X A) t)
      (thermalFinite ι Φ D (regionToAmbient ι X A) t) ≤
      2 * Real.exp R * (X.card:ℝ) * ‖A‖ * Real.exp (propagationSpeed d R S * |t| - i) := by
  rw [thermalFinite_local ι hcomp Φ (hX.trans h), thermalFinite_local ι hcomp Φ hX,
    ← regionToAmbient_comp ι hcomp h, dist_eq_norm, ← map_sub, regionToAmbient_norm ι hiso hq,
    regionEmbed_evolution, regionEmbed_trans]
  exact finiteRange_evolution Φ hΦ hq R hr hR S hs ht hX h i hz t A

end StationaryStates.Common
