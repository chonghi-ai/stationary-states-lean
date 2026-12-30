import StationaryStates.Batch52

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

theorem ambient_cover (X : Finset (Fin d → ℤ)) : ∃ n : ℕ, X ⊆ latticeBox d n := by
  obtain ⟨n, -, h⟩ := finite_latticeBox_cover 0 0 X
  exact ⟨_,h⟩

theorem ambient_cover_eventually (X : Finset (Fin d → ℤ)) :
    ∀ᶠ n in atTop, X ⊆ latticeBox d n := by
  obtain ⟨m, h⟩ := ambient_cover X
  filter_upwards [eventually_ge_atTop m] with n hn
  exact h.trans (latticeBox_mono hn)

def regionToAmbient (X : Finset (Fin d → ℤ)) : LocalObs X q →⋆ₐ[ℂ] E :=
  (ι (ambient_cover X).choose).comp (regionEmbed (ambient_cover X).choose_spec q)

include hcomp in
theorem regionToAmbient_eq {X : Finset (Fin d → ℤ)} {n : ℕ} (h : X ⊆ latticeBox d n)
    (A : LocalObs X q) : regionToAmbient ι X A = ι n (regionEmbed h q A) := by
  let m := (ambient_cover X).choose
  have hm : X ⊆ latticeBox d m := (ambient_cover X).choose_spec
  change ι m (regionEmbed hm q A) = _
  rw [← hcomp (le_max_left m n), ← hcomp (le_max_right m n) (regionEmbed h q A),
    regionEmbed_trans, regionEmbed_trans]

include hcomp in
theorem regionToAmbient_comp {X Y : Finset (Fin d → ℤ)} (h : X ⊆ Y) (A : LocalObs X q) :
    regionToAmbient ι Y (regionEmbed h q A) = regionToAmbient ι X A := by
  obtain ⟨m,hm⟩ := ambient_cover Y
  rw [regionToAmbient_eq ι hcomp hm, regionToAmbient_eq ι hcomp (h.trans hm), regionEmbed_trans]

include hiso in
theorem regionToAmbient_norm (hq : 1 ≤ q) (X : Finset (Fin d → ℤ)) (A : LocalObs X q) :
    ‖regionToAmbient ι X A‖ = ‖A‖ := by
  unfold regionToAmbient
  rw [StarAlgHom.comp_apply, hiso, regionEmbed_norm _ hq]

include hcomp in
theorem regionToAmbient_box (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    regionToAmbient ι _ A = ι n A := by
  rw [regionToAmbient_eq ι hcomp (le_refl (latticeBox d n)), regionEmbed_self]

end StationaryStates.Common
