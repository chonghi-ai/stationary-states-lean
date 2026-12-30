import StationaryStates.Common.OrbitDefect
import StationaryStates.Common.OrbitTestSpin

/-! The Lindblad origin tests and the all-site half-shift identity (hk).
The latter is obtained for arbitrary observables, by density. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {α : Type}
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)


def lindbladTest (x : Fin d → ℤ) (a : α) (r : ℝ) (B : QuasiLocal d q) : QuasiLocal d q :=
  B * defectSpin β κ Φ F x a r - defectSpin (-β) κ Φ F x a r * B

def QuasiLindbladBound (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (ν : QuasiLocal d q →L[ℂ] ℂ) (e : ℝ) : Prop :=
  ∀ (a : α) (r : ℝ) (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q),
    QuasiTestBound P ν (lindbladTest β κ Φ F 0 a r (regionToAmbient (quasiInclusion d q) Y A))
      e (2 * defectConstant β r * ‖A‖)

def QuasiHalfShift (ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  ∀ x a r B, ω (B * defectSpin β κ Φ F x a r) = ω (defectSpin (-β) κ Φ F x a r * B)

include hκ hΦ hq hR hr htr hf

theorem lindbladTest_shift (x : Fin d → ℤ) (a : α) (r : ℝ) (A : QuasiLocal d q) :
    latticeShift (quasiInclusion d q) x (lindbladTest β κ Φ F 0 a r A) =
      lindbladTest β κ Φ F x a r (latticeShift (quasiInclusion d q) x A) := by
  simp only [lindbladTest, map_sub, latticeShift_mul (quasiInclusion d q) quasiInclusion_norm
    quasiInclusion_comp (quasiInclusion_dense d q),
    defectSpin_shift _ κ hκ Φ hΦ F hq R hR hr htr hf, zero_add]

variable {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ} {T : FiniteSystem d q}
theorem QuasiCluster.half_shift (hP : QuasiDynamics T P) (h : QuasiCluster P ν ω)
    (ht : QuasiTranslation P) (hν : QuasiInvariant ν)
    {e : ℝ} (hb : QuasiLindbladBound β κ Φ F P ν e) :
    QuasiHalfShift β κ Φ F ω := by
  intro x a r B
  rw [← sub_eq_zero, ← map_sub]
  exact h.zero_translated hP ht hν (fun y => lindbladTest β κ Φ F y a r)
    ((continuous_id.mul continuous_const).sub (continuous_const.mul continuous_id))
    (fun v => lindbladTest_shift β κ hκ Φ hΦ F hq R hR hr htr hf v a r)
    e (fun u => 2 * defectConstant β r * u) (hb a r) x B

end StationaryStates.Common
