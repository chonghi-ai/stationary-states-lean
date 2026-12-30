import StationaryStates.Common.OrbitPartition

/-! Sum over spectral states outside X, keeping the density on X fixed.
This produces the unnormalized tensor factor needed for partial traces. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {S : Type} [DecidableEq S] {q : ℕ} {X Y : Finset S} (h : X ⊆ Y)

def exteriorPoint (ρ : Density (Config X q)) (U : unitary (LocalObs (Y \ X) q))
    (j : Config (Y \ X) q) : Density (Config Y q) :=
  Density.ofCoords (splitCfg h q) (ρ.tensor (spectralPoint U j))

theorem exteriorPoint_sum (ρ : Density (Config X q)) (U : unitary (LocalObs (Y \ X) q)) :
    ∑ j, (exteriorPoint h ρ U j).mat = regionEmbed h q ρ.mat := by
  change (∑ j, fromCoords (splitCfg h q) (ρ.mat ⊗ₖ (spectralPoint U j).mat)) =
    fromCoords (splitCfg h q) (ρ.mat ⊗ₖ 1)
  rw [← map_sum]
  apply congrArg
  ext i j
  simp only [sum_apply, kroneckerMap_apply]
  have he := congrArg (fun A : LocalObs (Y \ X) q => A i.2 j.2) (spectralPoint_sum U)
  simp only [sum_apply] at he
  rw [← Finset.mul_sum, he]

theorem exteriorPoint_mean (ρ : Density (Config X q)) (K : LocalObs (Y \ X) q)
    (hk : K.IsHermitian) (j : Config (Y \ X) q) :
    ((exteriorPoint h ρ hk.eigenvectorUnitary j).mat *
      regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q K).trace.re =
      hk.eigenvalues j := by
  rw [← restrictState_pairing, exteriorPoint,
    (restrictState_tensor h ρ (spectralPoint hk.eigenvectorUnitary j)).2]
  exact spectralPoint_mean K hk j

include h in
theorem exterior_partition (β : ℝ) (K : LocalObs (Y \ X) q) (hk : K.IsHermitian) :
    let h' : Y \ X ⊆ Y := Finset.sdiff_subset
    gibbsZ β (regionEmbed_hermitian h' q K hk).eigenvalues =
      (q : ℝ)^X.card * gibbsZ β hk.eigenvalues := by
  intro h'
  apply Complex.ofReal_injective
  rw [← thermalTrace_eq β _ _ _ (box_diagonal _ (regionEmbed_hermitian h' q K hk)),
    ← map_smul, ← regionEmbed_exp, regionEmbed_sdiff h, trace_fromCoords, trace_rightEmbed,
    thermalTrace_eq β _ _ _ (box_diagonal K hk)]
  simp only [Config, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Nat.cast_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]

end StationaryStates.Common
