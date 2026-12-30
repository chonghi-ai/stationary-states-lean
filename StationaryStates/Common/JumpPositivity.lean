import StationaryStates.Common.CPBasic
import StationaryStates.Common.TimeBalance

/-! Positive finite amplifications of the original Gaussian jump integral.
We integrate the whole block matrix, after checking each of its entries. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι]

open scoped Matrix.Norms.L2Operator in
theorem jump_order_closed (n : Type) [Fintype n] : OrderClosedTopology (Obs n) := by
  classical
  letI : CStarAlgebra (Obs n) := {}
  infer_instance

open scoped Matrix.Norms.Elementwise

/-- Integrability on each input suffices to commute every finite amplification
with the integral. No positivity or boundedness is assumed of the resulting map. -/
theorem isCP_integral (F : ℝ → Obs ι →ₗ[ℂ] Obs ι) (J : Obs ι →ₗ[ℂ] Obs ι)
    (hpos : ∀ s, IsCP (F s)) (hint : ∀ X, Integrable (fun s => F s X) volume)
    (hJ : ∀ X, J X = ∫ s, F s X) : IsCP J := by
  classical
  intro r _ A hA
  let B := fun s => cpBlock (fun i j => F s (A i j))
  have hB : Integrable B volume := by
    apply obs_integrable
    intro i j
    let e := (Matrix.entryLinearMap ℝ ℂ i.2 j.2 (m := ι) (n := ι)).toContinuousLinearMap
    exact e.integrable_comp (hint (A i.1 j.1))
  have he : cpBlock (fun i j => J (A i j)) = ∫ s, B s := by
    apply Matrix.ext
    intro i j
    rw [obs_integral_entry hB]
    change J (A i.1 j.1) i.2 j.2 = _
    rw [hJ, obs_integral_entry (hint _)]
    rfl
  rw [he, ← Matrix.nonneg_iff_posSemidef]
  letI := jump_order_closed (r × ι)
  exact integral_nonneg (fun s => (hpos s r A hA).nonneg)

variable [DecidableEq ι] (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

/-- The contribution for a single jump operator in the original time frame. -/
def jumpAverage (V : Obs ι) : Obs ι →ₗ[ℂ] Obs ι where
  toFun A := ∫ s, gaussianKernel s • ((boxJump β κ s H V)ᴴ * A * boxJump β κ s H V)
  map_add' A B := by
    simp only [mul_add, add_mul, smul_add, integral_add
      (boxJump_obs_integrable β κ hκ H hH V A) (boxJump_obs_integrable β κ hκ H hH V B)]
  map_smul' c A := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul,
      smul_comm (gaussianKernel _) c, integral_smul]

theorem isCP_jumpAverage (V : Obs ι) : IsCP (jumpAverage β κ hκ H hH V) := by
  let F := fun s => gaussianKernel s • transition (boxJump β κ s H V)
  refine isCP_integral F _ ?_ (boxJump_obs_integrable β κ hκ H hH V) (fun _ => rfl)
  intro s
  have he : F s = gaussianPDFReal 0 1 s • transition (boxJump β κ s H V) := by
    apply LinearMap.ext
    intro X
    exact gaussianKernel_smul_eq (fun t => transition (boxJump β κ t H V) X) s
  rw [he]
  exact (isCP_transition _).smul (gaussianPDFReal_nonneg 0 1 s)

end StationaryStates.Common
