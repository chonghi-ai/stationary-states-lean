import StationaryStates.Common.IsingBond

/-! The exact zero-field interaction. Each unordered pair occurs once,
and its value is −J times the product of its two spins. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open scoped Classical

def isingRead {Y : Finset (Fin 2 → ℤ)} (σ : Config Y 2) (x : Fin 2 → ℤ) :=
  if h : x ∈ Y then σ ⟨x,h⟩ else (0 : Fin 2)

def isingBondEnergy (J : ℝ) (Z : Finset (Fin 2 → ℤ)) (η : (Fin 2 → ℤ) → Fin 2) : ℝ :=
  if isingBond Z then -J * ∏ x ∈ Z, isingSign (η x) else 0

def isingInteraction (J : ℝ) (Z : Finset (Fin 2 → ℤ)) : LocalObs Z 2 :=
  diagonal (fun σ => (isingBondEnergy J Z (isingRead σ) : ℂ))

def isingEnergy (J : ℝ) (Y : Finset (Fin 2 → ℤ)) (σ : Config Y 2) : ℝ :=
  ∑ Z ∈ Y.powerset, isingBondEnergy J Z (isingRead σ)

theorem isingBondEnergy_pair (J : ℝ) (η : (Fin 2 → ℤ) → Fin 2) {x y : Fin 2 → ℤ}
    (h : isingAdjacent x y) :
    isingBondEnergy J {x,y} η = -J * (isingSign (η x) * isingSign (η y)) := by
  rw [isingBondEnergy, if_pos (show isingBond {x,y} from ⟨x,y,h,rfl⟩),
    Finset.prod_insert (by simpa using h.ne), Finset.prod_singleton]

theorem isingInteraction_hermitian (J : ℝ) (Z : Finset (Fin 2 → ℤ)) :
    (isingInteraction J Z).IsHermitian := by
  apply isHermitian_diagonal_of_self_adjoint
  ext σ
  simp

theorem isingInteraction_zero (J : ℝ) (Z : Finset (Fin 2 → ℤ)) (hz : ¬isingBond Z) :
    isingInteraction J Z = 0 := by
  simp [isingInteraction, isingBondEnergy, hz]

theorem isingInteraction_empty (J : ℝ) : isingInteraction J ∅ = 0 := by
  apply isingInteraction_zero
  rintro ⟨x,y,_,he⟩
  have hh : x ∈ (∅ : Finset (Fin 2 → ℤ)) := by rw [he]; simp
  simp at hh

theorem isingInteraction_range (J : ℝ) : InteractionRange (isingInteraction J) 1 := by
  intro Z hZ x hx y hy
  have hb : isingBond Z := by
    by_contra hn
    exact hZ (isingInteraction_zero J Z hn)
  obtain ⟨z,hz,rfl⟩ := isingBond_incident hb hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl|rfl
  · simp
  · exact (mem_latticeBall _ _ _).mp hz.ball

theorem isingInteraction_translates (J : ℝ) : InteractionTranslates (isingInteraction J) := by
  intro Z v
  ext σ τ : 2
  let e := configPullback Z v 2
  change isingInteraction J _ σ τ = isingInteraction J Z (e σ) (e τ)
  by_cases hs : σ = τ
  · subst τ
    rw [isingInteraction, isingInteraction, diagonal_apply_eq, diagonal_apply_eq]
    unfold isingBondEnergy
    simp only [isingBond_translate]
    split
    · rw [Finset.prod_image (show Set.InjOn (fun y => y-v) (Z : Set (Fin 2 → ℤ)) from
        fun _ _ _ _ h => sub_left_injective h)]
      congr 2
      refine Finset.prod_congr rfl fun z hz => ?_
      rw [isingRead, dif_pos (Finset.mem_image.mpr ⟨z,hz,rfl⟩), isingRead, dif_pos hz]
      rfl
    · rfl
  · rw [isingInteraction, isingInteraction, diagonal_apply_ne _ hs,
      diagonal_apply_ne _ (e.injective.ne hs)]

end StationaryStates.Common
