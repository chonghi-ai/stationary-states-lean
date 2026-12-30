import StationaryStates.Common.UcpBalanceEnergy
import StationaryStates.Common.UcpBalanceIntegral
import StationaryStates.Common.OrbitShiftPair
import StationaryStates.Common.OrbitBulk

/-! The same Gibbs component cancels at both ends of the trajectory.
The discrepancy is uniform in the mixing weight. -/
noncomputable section
namespace StationaryStates.Common
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L P : Obs ι →ₗ[ℂ] Obs ι} (hd : IsTraceDual L P) (hg : GKForm L)
    (σ γ : Density ι) (hp : P γ.mat = 0) (η : ℝ) (hη : 0 ≤ η) (h1 : η ≤ 1)

include hp in
theorem balance_regularized_pair {t : ℝ} (ht : 0 ≤ t) (A : Obs ι) :
    let ρ := densityMix σ γ η hη h1
    ((gkDensity hd hg ρ t).mat * A).trace - (ρ.mat * A).trace =
      (1-η) • ((σ.mat * opExp t L A).trace - (σ.mat * A).trace) := by
  intro ρ
  have hm : (γ.mat * opExp t L A).trace = (γ.mat * A).trace := by
    rw [← opExp_dual t L P hd,opExp_fixed _ _ _ hp]
  rw [gkDensity_pair hd hg ρ ht]
  dsimp only [ρ,densityMix]
  rw [Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    trace_smul,trace_smul,trace_smul,trace_smul,hm,smul_sub,add_sub_add_right_eq_sub]

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    (hgk : ∀ Y D x, GKForm (T Y D x))
    {n r : ℕ} {J : LocalObs (latticeBox d n) q →ₗ[ℂ] LocalObs (latticeBox d n) q}
    (hj : IsTraceDual (interiorSum T n) J)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)

include hc hb in
theorem balance_discrepancy_of_bulk (Γ : Density (Config (latticeBox d n) q))
    (hΓ : J Γ.mat = 0) (hr : r ≤ n) {δ : ℝ}
    (hu : ∀ A : LocalObs (latticeBox d r) q,
      let I := quasiInclusion d q
      ‖ν (ambientFlow I T n 1 (I r A)) - ν (I r A)‖ ≤ δ * ‖A‖) :
    let ρ := densityMix (hν.density (latticeBox d n)) Γ η hη h1
    balanceDiscrepancy (latticeBox_mono hr) ρ (gkDensity hj (interiorSum_gk hgk n) ρ 1) δ := by
  intro ρ A
  let I := quasiInclusion d q
  let B := regionEmbed (latticeBox_mono hr) q A
  have hw : ‖((hν.density (latticeBox d n)).mat * opExp 1 (interiorSum T n) B).trace -
      ((hν.density (latticeBox d n)).mat * B).trace‖ ≤ δ * ‖A‖ := by
    rw [hν.density_pair,hν.density_pair,regionToAmbient_box I quasiInclusion_comp,
      regionToAmbient_box I quasiInclusion_comp,interiorSum,
      ← ambientFlow_apply I quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
        T hc hb (le_refl n)]
    unfold B
    rw [quasiInclusion_comp hr]
    exact hu A
  rw [balance_regularized_pair hj (interiorSum_gk hgk n) _ Γ hΓ η hη h1 zero_le_one,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hη)).trans hw

end StationaryStates.Common
