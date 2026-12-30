import StationaryStates.Common.TripleSpan
import StationaryStates.Common.BoxSupport

/-! A L849–851. Extend the two composition formulas by linearity. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {Ω : Type} [DecidableEq Ω] {X Z Y W : Finset Ω} {q : ℕ}
variable {h : X ⊆ Y} {g : Z ⊆ Y} {k : W ⊆ Y}
variable {Q P : LocalObs Y q →ₗ[ℂ] LocalObs Y q}

theorem supported_commute (hQ : BoxSupported h Q) (hP : BoxSupported g P)
    (hd : Disjoint X Z) : Q.comp P = P.comp Q := by
  apply LinearMap.ext
  intro R
  have hr : R ∈ (⊤ : Submodule ℂ (LocalObs Y q)) := Submodule.mem_top
  rw [← triple_span h g hd q] at hr
  refine LinearMap.eqOn_span (f := Q.comp P) (g := P.comp Q) ?_ hr
  rintro _ ⟨A, B, C, rfl⟩
  obtain ⟨e, e'⟩ := supported_compositions hQ hP Finset.sdiff_subset hd
    Finset.disjoint_sdiff A B C
  exact e.trans e'.symm

theorem supported_commute_apply (hQ : BoxSupported h Q) (hP : BoxSupported g P)
    (hd : Disjoint X Z) (R : LocalObs Y q) : Q (P R) = P (Q R) :=
  DFunLike.congr_fun (supported_commute hQ hP hd) R

end StationaryStates.Common
