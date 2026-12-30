import StationaryStates.Common.PauliString

/-! B Theorems 2.8 and 2.9. Nonidentity Pauli strings in singleton
configuration coordinates, with arbitrary common enumeration of the
basis vectors and of the coupling labels. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {p : ℕ}

variable {d q : ℕ} {α : Type}

abbrev PauliIndex (p : ℕ) := {u : Fin p → Fin 4 // u ≠ 0}

def PauliFamily (p : ℕ) (F : (x : Fin d → ℤ) → α → LocalObs {x} q) : Prop :=
  ∃ e : Fin q ≃ (Fin p → Fin 2), ∃ a : α ≃ PauliIndex p,
    ∀ x i, F x i = singleAlgebra x q (fromCoords e (pauliString (a i).val))

def pauliCoords (p : ℕ) : Fin (2^p) ≃ (Fin p → Fin 2) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def pauliCouplings (d p : ℕ) (x : Fin d → ℤ) (i : PauliIndex p) : LocalObs {x} (2^p) :=
  singleAlgebra x (2^p) (fromCoords (pauliCoords p) (pauliString i.val))

theorem pauliCouplings_family (d p : ℕ) : PauliFamily p (pauliCouplings d p) :=
  ⟨pauliCoords p, Equiv.refl _, fun _ _ => rfl⟩

theorem pauliIndex_card (p : ℕ) : Fintype.card (PauliIndex p) = 4^p - 1 := by
  unfold PauliIndex
  rw [Fintype.card_subtype_compl (fun u : Fin p → Fin 4 => u = 0),
    Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

variable {F : (x : Fin d → ℤ) → α → LocalObs {x} q} (h : PauliFamily p F)
include h

theorem PauliFamily.dimension : q = 2^p := by
  obtain ⟨e,_⟩ := h
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_congr e

theorem PauliFamily.card [Fintype α] : Fintype.card α = q^2-1 := by
  have hd := h.dimension
  obtain ⟨_,a,_⟩ := h
  rw [Fintype.card_congr a, pauliIndex_card, hd, ← pow_mul, mul_comm p, pow_mul]
  rfl

theorem PauliFamily.translates : SiteTranslates F := by
  obtain ⟨e,a,hF⟩ := h
  intro x i
  rw [hF,hF]
  ext σ τ : 2
  rfl

theorem PauliFamily.hermitian (x : Fin d → ℤ) (i : α) : (F x i).IsHermitian := by
  obtain ⟨e,a,hF⟩ := h
  rw [hF, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star, ← map_star,
    Matrix.star_eq_conjTranspose, (pauliString_hermitian _).eq]

theorem PauliFamily.square (x : Fin d → ℤ) (i : α) : F x i * F x i = 1 := by
  obtain ⟨e,a,hF⟩ := h
  rw [hF, ← map_mul, ← map_mul, pauliString_square, map_one, map_one]

theorem PauliFamily.traceless (x : Fin d → ℤ) (i : α) : (F x i).trace = 0 := by
  obtain ⟨e,a,hF⟩ := h
  rw [hF, singleAlgebra, trace_fromCoords, trace_fromCoords, pauliString_traceless (a i).property]

theorem PauliFamily.trace_mul [DecidableEq α] (x : Fin d → ℤ) (i j : α) :
    (F x i * F x j).trace = if i = j then (q:ℂ) else 0 := by
  have hd := h.dimension
  obtain ⟨e,a,hF⟩ := h
  rw [hF, hF, singleAlgebra, ← map_mul, ← map_mul, trace_fromCoords, trace_fromCoords,
    pauliString_trace_mul]
  simp only [Subtype.val_inj, a.apply_eq_iff_eq, hd, Nat.cast_pow, Nat.cast_ofNat]

theorem PauliFamily.ne_zero (x : Fin d → ℤ) (i : α) : F x i ≠ 0 := by
  classical
  have hq : q ≠ 0 := by rw [h.dimension]; positivity
  intro hz
  have ht := h.trace_mul x i i
  rw [hz, zero_mul, Matrix.trace_zero, if_pos rfl] at ht
  exact hq (by exact_mod_cast ht.symm)

theorem PauliFamily.nonzero (hp : 1 ≤ p) : ∃ i, F 0 i ≠ 0 := by
  have hn := h.ne_zero
  obtain ⟨_,a,_⟩ := h
  have hu : (fun _ : Fin p => (1 : Fin 4)) ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he ⟨0,hp⟩)
  exact ⟨a.symm ⟨_,hu⟩, hn _ _⟩

end StationaryStates.Common
