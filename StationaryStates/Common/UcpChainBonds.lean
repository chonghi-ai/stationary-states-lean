import StationaryStates.Common.UcpChainHamiltonian

/-! B, Theorem 2.9(i), lines 1922–1928. The open-chain normalization
is uniform in the volume, including the zero-interaction case. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {q : ℕ} (Φ : (Z : Finset (Fin 1 → ℤ)) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (h0 : Φ ∅ = 0) (hr : InteractionRange Φ 1)
    (htr : InteractionTranslates Φ)

def ChainUnitBonds (N : ℕ) (H : LocalObs (latticeBox 1 N) q) : Prop :=
  ∃ B : (i : ↥(chainStarts N)) → LocalObs (chainEdge i.val) q,
    (∀ i, (B i).IsHermitian ∧ ‖B i‖ ≤ 1) ∧
    H = ∑ i, regionEmbed (chainEdge_subset i.property) q (B i)

def chainScale : ℝ :=
  if originInteractionNorm Φ = 0 then 1 else 2 * originInteractionNorm Φ

theorem chainScale_bound : 2 * originInteractionNorm Φ ≤ chainScale Φ := by
  rw [chainScale]
  split
  · rename_i h
    simp [h]
  · exact le_rfl

theorem chainScale_pos : 0 < chainScale Φ := by
  rw [chainScale]
  split
  · exact zero_lt_one
  · rename_i h
    exact mul_pos zero_lt_two (lt_of_le_of_ne (originInteractionNorm_nonneg Φ) (Ne.symm h))

variable [NeZero q]

include hΦ h0 hr in
theorem chain_unit_bonds_of_strength {S J : ℝ}
    (hS : SiteStrength Φ S) (hJ : 0 < J) (hbound : 2*S ≤ J) (N : ℕ) (hN : 1 ≤ N) :
    ChainUnitBonds N (J⁻¹ • boxHamiltonian (latticeBox 1 N) q Φ) := by
  refine ⟨fun i => J⁻¹ • chainBond Φ N i.val,fun i => ⟨?_,?_⟩,?_⟩
  · dsimp only
    rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,star_trivial,
      (chainBond_hermitian Φ hΦ N i.val).eq]
  · dsimp only
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hJ)]
    exact (inv_mul_le_iff₀ hJ).mpr ((chainBond_norm Φ h0 hS N i.val).trans
      (hbound.trans_eq (mul_one J).symm))
  · rw [chainBond_sum Φ h0 hr N hN,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← Complex.coe_smul,← Complex.coe_smul J⁻¹ (chainBond Φ N i.val),map_smul]

include hΦ h0 hr htr in
theorem chain_unit_bonds (N : ℕ) (hN : 1 ≤ N) :
    ChainUnitBonds N ((chainScale Φ)⁻¹ • boxHamiltonian (latticeBox 1 N) q Φ) :=
  chain_unit_bonds_of_strength Φ hΦ h0 hr (originInteractionNorm_strength Φ hr htr)
    (chainScale_pos Φ) (chainScale_bound Φ) N hN

end StationaryStates.Common
