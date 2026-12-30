import StationaryStates.Common.UcpDlrRepresents

/-! Consistent cylinder probabilities determine a unique diagonal state.
A finite-box limit suffices since every local test eventually has the
same value on every larger box. -/
noncomputable section
namespace StationaryStates.Common
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {p : DlrLaw} (hp : DlrProbability p)

def DlrProbability.density (hp : DlrProbability p) (Y : Finset (Fin 2 → ℤ)) :
    Density (Config Y 2) where
  mat := dlrDiagonal p Y
  positive := PosSemidef.diagonal (fun σ => Complex.nonneg_iff.mpr ⟨hp.1 Y σ,rfl⟩)
  normalized := by
    rw [dlrDiagonal,trace_diagonal,← Complex.ofReal_sum,hp.2.1,Complex.ofReal_one]

theorem DlrProbability.restrict {X Y : Finset (Fin 2 → ℤ)} (h : X ⊆ Y) :
    restrictState h (hp.density Y) = hp.density X := by
  apply Density.eq_of_mat
  ext σ τ : 2
  change partialTrace h 2 (dlrDiagonal p Y) σ τ = dlrDiagonal p X σ τ
  rw [partialTrace_apply,dlrDiagonal,dlrDiagonal]
  by_cases hs : σ = τ
  · subst τ
    simp only [diagonal_apply_eq,← Complex.ofReal_sum,hp.2.2 X Y h σ]
  · rw [diagonal_apply_ne _ hs]
    refine Finset.sum_eq_zero fun b _ => diagonal_apply_ne _ ?_
    intro he
    exact hs (congrArg Prod.fst ((splitCfg h 2).symm.injective he))

include hp in
theorem DlrProbability.lift :
    ∃! ν, QuasiState ν ∧ DlrRepresents p ν := by
  let γ : BoxEquilibrium 2 2 := fun n => hp.density (latticeBox 2 n)
  obtain ⟨F,ν,hF,hf,h⟩ := boxLimitAlong_exists γ
  have hν : DlrRepresents p ν := by
    intro X A
    let B := fun n => if hx : X ⊆ latticeBox 2 n then regionEmbed hx 2 A else 0
    have hB : Tendsto (fun n => quasiInclusion 2 2 n (B n)) atTop
        (𝓝 (regionToAmbient (quasiInclusion 2 2) X A)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [ambient_cover_eventually X] with n hn
      rw [regionToAmbient_eq _ quasiInclusion_comp hn]
      simp only [B,dif_pos hn]
    refine tendsto_nhds_unique (h _ B hB) (tendsto_const_nhds.congr' ?_)
    filter_upwards [(ambient_cover_eventually X).filter_mono hf] with n hn
    simp only [B,dif_pos hn,γ]
    rw [← restrictState_pairing,hp.restrict,← dlrDiagonal_pair]
    rfl
  exact ⟨ν,⟨h.state,hν⟩,fun _ hω => hω.2.unique hν⟩

end StationaryStates.Common
