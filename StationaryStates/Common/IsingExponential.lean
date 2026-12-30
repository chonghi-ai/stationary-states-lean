import StationaryStates.Common.IsingNorm

/-! Diagonal invariance for arbitrary finite interior sums and all
real exponential parameters. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable (β κ J : ℝ) (hκ : 0 < κ)
    {Y : Finset (Fin 2 → ℤ)} {x : Fin 2 → ℤ} (hx : x ∈ Y)

theorem isingExp_diagonal_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Obs ι →ₗ[ℂ] Obs ι) (D : Submodule ℝ (Obs ι))
    (h : ∀ B ∈ D, L B ∈ D) (t : ℝ) (A : Obs ι) (hA : A ∈ D) :
    opExp t L A ∈ D := by
  have hp (n : ℕ) : (L ^ n) A ∈ D := by
    induction n with
    | zero => rw [pow_zero]; exact hA
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact h _ ih
  apply D.closed_of_finiteDimensional.mem_of_tendsto (opExp_hasSum t L A)
  exact Filter.Eventually.of_forall (fun s => D.sum_mem fun n _ => D.smul_mem _ (hp n))

theorem isingExp_diagonal {X : Finset (Fin 2 → ℤ)} (h : X ⊆ Y)
    (t : ℝ) (f : Config Y 2 → ℂ) :
    ∃ g : Config Y 2 → ℂ, diagonal g =
      opExp t (∑ x ∈ X, isingSystem β κ J hκ Y Y x) (diagonal f) := by
  let D := LinearMap.range (diagonalLinearMap (Config Y 2) ℝ ℂ)
  refine isingExp_diagonal_aux _ D ?_ t _ ⟨f,rfl⟩
  rintro _ ⟨g,rfl⟩
  rw [LinearMap.sum_apply]
  refine D.sum_mem fun z hz => ?_
  exact ⟨_, (isingSystem_diagonal β κ J hκ (h hz) g).symm⟩

theorem isingExp_bulk (H : ℕ) (h : Y ⊆ latticeBox 2 H) (t : ℝ) (f : Config Y 2 → ℂ) :
    quasiInclusion 2 2 H
      (opExp t (∑ x ∈ bulkInterior 2 H, isingSystem β κ J hκ (latticeBox 2 H) (latticeBox 2 H) x)
        (regionEmbed h 2 (diagonal f))) ∈ isingDiagonal := by
  have hb : bulkInterior 2 H ⊆ latticeBox 2 H := latticeBox_mono (Nat.sub_le _ _)
  rw [ising_embed_diagonal]
  obtain ⟨g,hg⟩ := isingExp_diagonal β κ J hκ hb t (fun σ => f (restrictCfg h σ))
  rw [← hg, ← regionToAmbient_box _ quasiInclusion_comp]
  exact isingCylinder_mem _ g

end StationaryStates.Common
