import StationaryStates.Common.IsingInteraction

/-! The interaction and its sum use the actual tensor inclusions.
In particular all terms commute in every common volume. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open scoped Classical

theorem ising_embed_diagonal {S : Type} [DecidableEq S] {X Y : Finset S}
    (h : X ⊆ Y) (f : Config X 2 → ℂ) :
    regionEmbed h 2 (diagonal f) = diagonal (fun σ => f (restrictCfg h σ)) := by
  ext σ τ : 2
  rw [regionEmbed_apply]
  by_cases he : σ = τ
  · subst τ
    rw [if_pos (show AgreeOff X σ σ from fun _ _ => rfl), diagonal_apply_eq, diagonal_apply_eq]
  rw [diagonal_apply_ne _ he]
  split
  · rename_i ha
    refine diagonal_apply_ne _ ?_
    intro hs
    apply he
    funext i
    by_cases hx : i.val ∈ X
    · exact congrFun hs ⟨i.val,hx⟩
    · exact ha i hx
  · rfl

theorem isingInteraction_embed (J : ℝ) {Z Y : Finset (Fin 2 → ℤ)} (h : Z ⊆ Y) :
    regionEmbed h 2 (isingInteraction J Z) =
      diagonal (fun σ => (isingBondEnergy J Z (isingRead σ) : ℂ)) := by
  rw [isingInteraction, ising_embed_diagonal]
  refine congrArg diagonal (funext fun σ => ?_)
  unfold isingBondEnergy
  split
  · congr 2
    refine Finset.prod_congr rfl fun z hz => ?_
    rw [isingRead, dif_pos hz, isingRead, dif_pos (h hz)]
    rfl
  · rfl

theorem isingInteraction_commutes (J : ℝ) : InteractionCommutes (isingInteraction J) := by
  intro Y Z W h g
  rw [isingInteraction_embed J h, isingInteraction_embed J g]
  change _ * _ = _ * _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun _ => mul_comm _ _)

theorem isingHamiltonian_diagonal (J : ℝ) (Y : Finset (Fin 2 → ℤ)) :
    boxHamiltonian Y 2 (isingInteraction J) =
      diagonal (fun σ => (isingEnergy J Y σ : ℂ)) := by
  ext σ τ : 2
  rw [boxHamiltonian, Matrix.sum_apply]
  simp only [isingInteraction_embed]
  by_cases he : σ = τ
  · subst τ
    simp only [diagonal_apply_eq, isingEnergy, Complex.ofReal_sum]
    exact (Finset.sum_subtype Y.powerset (fun Z => (Iff.rfl : Z ∈ Y.powerset ↔ Z ∈ Y.powerset))
      (fun Z => (isingBondEnergy J Z (isingRead σ) : ℂ))).symm
  · simp [Matrix.diagonal_apply_ne _ he]

end StationaryStates.Common
