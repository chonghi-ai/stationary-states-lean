import StationaryStates.Common.IsingLocal
import StationaryStates.Common.SiteLimitModels

/-! A Lemma 9.3. The single-site operator on the completed
quasi-local algebra restricts to the exact local flip formula. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable (β κ J : ℝ) (hκ : 0 < κ)
    {Y : Finset (Fin 2 → ℤ)} {x : Fin 2 → ℤ} (hx : x ∈ Y)

open Filter Topology

set_option maxHeartbeats 700000 in
theorem isingSite_cylinder (x : Fin 2 → ℤ) (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) :
    siteLimit (quasiInclusion 2 2) (isingSystem β κ J hκ) x (isingCylinder Y f) =
    isingLocalRate β κ J x * (isingGlobalX x * isingCylinder Y f * isingGlobalX x -
      isingCylinder Y f) := by
  let I := quasiInclusion 2 2
  let T := isingSystem β κ J hκ
  obtain ⟨_,_,_,hlocal,_⟩ := commuting_quasiLocality β κ hκ (isingInteraction J)
    (isingInteraction_hermitian J) isingCouplings (by decide) 1 (isingInteraction_range J)
    isingCouplings_translates 0 le_rfl (isingInteraction_commutes J)
  have hc : SystemCompatible T := (lindbladSystem_structural 2 β κ hκ
    (isingInteraction J) (isingInteraction_hermitian J) isingCouplings).2.2
  have hb := (translated_system_bounds 2 (by decide) β κ hκ (isingInteraction J)
    (isingInteraction_hermitian J) isingCouplings isingCouplings_translates 0 le_rfl).1
  have ha : Continuous (fun G : QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2 => G (isingCylinder Y f)) :=
    continuous_id.clm_apply continuous_const
  have ht : Tendsto (fun n => quasiSite I T (latticeBox 2 n) x (isingCylinder Y f))
      atTop (𝓝 (siteLimit I T x (isingCylinder Y f))) :=
    (ha.tendsto _).comp ((hlocal.1 x).comp (siteBoxes_cofinal 2))
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [ambient_cover_eventually Y, ambient_cover_eventually (latticeBall 1 x)]
    with n hY hB
  have hx' := hB (center_in_ball _ _)
  rw [← isingCylinder_embed hY, isingLocal_diagonal β κ J hκ hB, isingCylinder,
    regionToAmbient_box _ quasiInclusion_comp, regionToAmbient_box _ quasiInclusion_comp,
    quasiSite_apply I quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense 2 2)
      T hc hb hx' (Finset.Subset.refl _)]

theorem isingSite_diagonal (x : Fin 2 → ℤ) {A : QuasiLocal 2 2} (hA : A ∈ isingDiagonal) :
    siteLimit (quasiInclusion 2 2) (isingSystem β κ J hκ) x A =
    isingLocalRate β κ J x * (isingGlobalX x * A * isingGlobalX x - A) := by
  let P := siteLimit (quasiInclusion 2 2) (isingSystem β κ J hκ) x
  let F := fun B => isingLocalRate β κ J x * (isingGlobalX x * B * isingGlobalX x - B)
  refine closure_minimal (t := {B | P B = F B}) ?_
    (isClosed_eq P.continuous (by unfold F; fun_prop)) hA
  rintro _ ⟨Z,g,rfl⟩
  exact isingSite_cylinder β κ J hκ x Z g

end StationaryStates.Common
