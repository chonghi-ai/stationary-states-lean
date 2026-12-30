import StationaryStates.Common.IsingNorm

/-! Lift the whole classical flip expression into any volume
containing the updated site and its neighbouring bonds. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable (β κ J : ℝ) (hκ : 0 < κ)
    {Y : Finset (Fin 2 → ℤ)} {x : Fin 2 → ℤ} (hx : x ∈ Y)

theorem isingLocalRate_region (h : latticeBall 1 x ⊆ Y) :
    isingLocalRate β κ J x =
      isingCylinder Y (fun σ => (isingRate β κ (isingDelta J x (isingRead σ)) : ℂ)) := by
  rw [isingLocalRate, ← isingCylinder_embed h]
  congr 1
  funext σ
  have he : restrictCfg h σ = isingAssign (latticeBall 1 x) (isingRead σ) := by
    exact congrArg (restrictCfg h) (isingAssign_read σ).symm
  rw [he, isingDelta_read _ _ _ (Finset.Subset.refl _)]

include hx in
theorem isingGlobalX_sandwich (f : Config Y 2 → ℂ) :
    isingGlobalX x * isingCylinder Y f * isingGlobalX x =
      isingCylinder Y (fun σ => f (isingFlip (⟨x,hx⟩ : ↥Y) σ)) := by
  let h := Finset.singleton_subset_iff.mpr hx
  let X := regionEmbed h 2 (isingCouplings x false)
  have hX : X.IsHermitian := regionEmbed_hermitian _ _ _ (isingCouplings_hermitian x false)
  have he : isingGlobalX x = regionToAmbient (quasiInclusion 2 2) Y X :=
    (regionToAmbient_comp _ quasiInclusion_comp h _).symm
  rw [he, isingCylinder, isingCylinder, ← map_mul, ← map_mul]
  congr 1
  nth_rw 1 [← hX.eq]
  rw [show X = _ from isingCouplings_X hx, isingPerm_sandwich _
    (isingFlip_self (⟨x,hx⟩ : ↥Y)).injective]
  simp only [star_one, one_mul]

include hx in
theorem isingLocal_formula (h : latticeBall 1 x ⊆ Y) (f : Config Y 2 → ℂ) :
    isingLocalRate β κ J x * (isingGlobalX x * isingCylinder Y f * isingGlobalX x -
      isingCylinder Y f) =
    isingCylinder Y (fun σ => (isingRate β κ (isingDelta J x (isingRead σ)) : ℂ) *
      (f (isingFlip (⟨x,hx⟩ : ↥Y) σ)-f σ)) := by
  rw [isingGlobalX_sandwich hx, isingLocalRate_region β κ J h]
  unfold isingCylinder
  rw [← map_sub, ← map_mul, diagonal_sub, diagonal_mul_diagonal]

theorem isingLocal_diagonal (h : latticeBall 1 x ⊆ Y) (f : Config Y 2 → ℂ) :
    isingLocalRate β κ J x * (isingGlobalX x * isingCylinder Y f * isingGlobalX x -
      isingCylinder Y f) =
    regionToAmbient (quasiInclusion 2 2) Y (isingSystem β κ J hκ Y Y x (diagonal f)) := by
  have hx' := h (center_in_ball _ _)
  have hn : isingNeighbors x ⊆ Y := fun _ hy => h (isingNeighbors_mem.mp hy).ball
  rw [isingLocal_formula β κ J hx' h, isingSystem_diagonal β κ J hκ hx', isingCylinder]
  simp only [isingEnergyChange_eq J hx' hn]

end StationaryStates.Common
