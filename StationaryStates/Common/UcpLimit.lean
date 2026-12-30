import StationaryStates.Common.UcpExtension

/-! Closedness of the positive cone at every matrix level implies complete
positivity for the local pointwise limit of finite interior evolutions. -/
noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))

theorem local_cp_limit [PartialOrder E] [StarOrderedRing E]
    {m : ℕ} (L : ℕ → LocalObs (latticeBox d m) q → E) (F : E →L[ℂ] E)
    (h : ∀ A, Tendsto (fun H => L H A) atTop (𝓝 (F (ι m A))))
    {r : Type} [Fintype r] (A : r → r → LocalObs (latticeBox d m) q)
    (hL : ∀ᶠ H in atTop, 0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j => L H (A i j))) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j => F (ι m (A i j))) := by
  have ht : Tendsto (fun H => CStarMatrix.ofMatrix (Matrix.of fun i j => L H (A i j)))
      atTop (𝓝 (CStarMatrix.ofMatrix (Matrix.of fun i j => F (ι m (A i j))))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h (A i j)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht hL

include hcomp hdense in
theorem interior_limit_cp {T : FiniteSystem d q} (hg : ∀ Y D x, GKForm (T Y D x))
    {t : ℝ} (ht : 0 ≤ t) (F : E →L[ℂ] E)
    (hap : ∀ (r : ℕ) (A : LocalObs (latticeBox d r) q),
      Tendsto (fun H => if h : r ≤ H then ι H (interiorTrajectory T A H h t) else 0)
        atTop (𝓝 (F (ι r A)))) :
    IsAmbientCP F := by
  letI : PartialOrder E := CStarAlgebra.spectralOrder E
  letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  intro r hr M hM
  refine ambient_cp_of_local ι hcomp hdense F (r := r) ?_ M hM
  intro m A hA
  let L (H : ℕ) (X : LocalObs (latticeBox d m) q) :=
    if h : m ≤ H then ι H (interiorTrajectory T X H h t) else 0
  refine local_cp_limit ι L F (hap m) A ?_
  filter_upwards [eventually_ge_atTop m] with H hH
  simp only [L, dif_pos hH]
  exact interiorTrajectory_cp_ambient hg hH ht (ι H) A hA

end StationaryStates.Common
