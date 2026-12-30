import StationaryStates.Common.UcpChainBonds
import StationaryStates.Common.ChainEstimate

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
variable {q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (Φ : (Z : Finset (Fin 1 → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin 1 → ℤ) → α → LocalObs {x} q)
    (h0 : Φ ∅ = 0) (hr : InteractionRange Φ 1) (htr : InteractionTranslates Φ)
    {p : ℕ} (hp : 1 ≤ p) (hpauli : PauliFamily p F)

/-- CDL, open chain. Every edge term has norm at most one. The positive
decay exponent may depend on the inverse temperature and the local dimension,
but is common to all chain lengths and all such Hamiltonians. -/
def CDLUnitInput (q p : ℕ) [NeZero q] (α : Type) [Fintype α] (b : ℝ) : Prop :=
  1 ≤ p → q = 2^p → 0 < b →
    ∃ k : ℝ, 0 < k ∧ ∀ F : (x : Fin 1 → ℤ) → α → LocalObs {x} q, PauliFamily p F →
      ∀ N : ℕ, 1 ≤ N → ∀ H : LocalObs (latticeBox 1 N) q, ChainUnitBonds N H →
        OpenChainDecay F b k N H

include h0 hr htr hp hpauli

theorem chain_gaussian (input : CDLUnitInput q p α (Real.sqrt 8 * chainScale Φ)) :
    ∃ k : ℝ, 0 < k ∧ BoxRenyiDecay (gaussianBoxes Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) k := by
  have hj := chainScale_pos Φ
  obtain ⟨k,hk,h⟩ := input hp hpauli.dimension (by positivity)
  exact ⟨k,hk,scaledChain_decay Φ hΦ F _ hj k
    (fun N hn => h F hpauli N hn _ (chain_unit_bonds Φ hΦ h0 hr htr N hn))⟩

theorem theoremB29_chain (θ : ℝ) (hθ : 0 < θ)
    (input : CDLUnitInput q p α (Real.sqrt 8 * chainScale Φ)) :
    ∃ k : ℝ, 0 < k ∧
      BoxMixingRate (clockBoxes litBeta litKappa litKappa_pos Φ hΦ F θ) (gibbsBoxes litBeta Φ hΦ) (2 * Real.sqrt (gibbsVolumeRate q litBeta (originInteractionNorm Φ))) (1/2)
        ((clockFactor litBeta litKappa θ (F 0)) * k/(2*litRate)) ∧
      MatchedLimit Φ hΦ (clockSystem q litBeta litKappa litKappa_pos Φ hΦ F θ) ((clockFactor litBeta litKappa θ (F 0)) * k/(2*litRate)) := by
  obtain ⟨k,hk,hg⟩ := chain_gaussian Φ hΦ F h0 hr htr hp hpauli input
  exact ⟨k,hk,cdl_clock_rate Φ hΦ F 1 hr htr hpauli.translates hpauli.hermitian h0 θ hθ hg,
    theoremB29_of_CDL Φ hΦ F le_rfl (NeZero.pos q) 1 le_rfl hr htr hpauli.translates hpauli.hermitian
      h0 θ hθ hk (hpauli.nonzero hp) hg⟩

end StationaryStates.Common
