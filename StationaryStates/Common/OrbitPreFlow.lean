import StationaryStates.Common.OrbitRelative
import StationaryStates.Common.UcpRenyiDerivative

/-! Trace-dual trajectories of density matrices, including the derivative
at zero taken from within the time half-line. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L P : Obs ι →ₗ[ℂ] Obs ι} (hd : IsTraceDual L P) (hg : GKForm L)
    (σ γ : Density ι)

def gkDensity (t : ℝ) : Density ι :=
  (gkFlow_density hd hg (le_max_left 0 t) σ).choose

theorem gkDensity_mat {t : ℝ} (ht : 0 ≤ t) :
    (gkDensity hd hg σ t).mat = opExp t P σ.mat := by
  exact (gkFlow_density hd hg (le_max_left 0 t) σ).choose_spec.trans (by rw [max_eq_right ht])

theorem gkDensity_zero : (gkDensity hd hg σ 0).mat = σ.mat := by
  rw [gkDensity_mat hd hg σ le_rfl,opExp_zero]
  rfl

theorem gkDensity_pair {t : ℝ} (ht : 0 ≤ t) (B : Obs ι) :
    ((gkDensity hd hg σ t).mat * B).trace = (σ.mat * opExp t L B).trace := by
  rw [gkDensity_mat hd hg σ ht, opExp_dual _ _ _ hd]

theorem gkDensity_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => (gkDensity hd hg σ u).mat)
      (P (gkDensity hd hg σ t).mat) (Set.Ici 0) t := by
  rw [gkDensity_mat hd hg σ ht]
  exact (opExp_matrix_deriv P σ.mat t).hasDerivWithinAt.congr
    (fun _ hu => gkDensity_mat hd hg σ hu) (gkDensity_mat hd hg σ ht)

theorem gkDensity_lower (hp : P γ.mat = 0) {c : ℝ}
    (hl : c • γ.mat ≤ σ.mat) {t : ℝ} (ht : 0 ≤ t) :
    c • γ.mat ≤ (gkDensity hd hg σ t).mat := by
  have h := traceDual_positive (opExp_dual t L P hd) (gkForm_cp hg ht) (Matrix.le_iff.mp hl)
  rw [map_sub, LinearMap.map_smul_of_tower,opExp_fixed t _ _ hp] at h
  rw [gkDensity_mat hd hg σ ht]
  exact Matrix.le_iff.mpr h

end StationaryStates.Common
