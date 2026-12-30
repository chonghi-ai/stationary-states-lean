import StationaryStates.Common.PauliSpan
import StationaryStates.Common.MatchedFrame

/-! The chain and Pauli hypotheses imply algebra generation at every
site, throughout all ambient lattice dimensions. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {p : ℕ}

variable {d q : ℕ} {α : Type} [Fintype α]
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

theorem ChainBasis.generate [DecidableEq α] [NeZero q] (hf : SiteTranslates F)
    (h : ChainBasis F) (x : Fin d → ℤ) : Algebra.adjoin ℂ (Set.range (F x)) = ⊤ := by
  have hd := (Fintype.card_congr (singleCoords x q)).trans (Fintype.card_fin q)
  refine traceBasis_generate (F x) (NeZero.pos q) hd h.1 ?_ ?_
  · intro i
    rw [hf x i,siteTransport,trace_fromCoords,h.2.2.1]
  · intro i j
    rw [hf x i,hf x j,← map_mul,siteTransport,trace_fromCoords,h.2.2.2]

variable {F} (h : PauliFamily p F)
include h

theorem PauliFamily.chainBasis [DecidableEq α] : ChainBasis F :=
  ⟨h.card, h.hermitian 0, h.traceless 0, h.trace_mul 0⟩

theorem PauliFamily.generate (x : Fin d → ℤ) :
    Algebra.adjoin ℂ (Set.range (F x)) = ⊤ := by
  classical
  haveI : NeZero q := ⟨by rw [h.dimension]; positivity⟩
  exact ChainBasis.generate F h.translates h.chainBasis x

end StationaryStates.Common
