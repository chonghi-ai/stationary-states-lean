import StationaryStates.Common.TraceStates
import StationaryStates.Common.UcpPredual
import StationaryStates.Common.MixingTimes

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} {T : FiniteSystem d q} (P : BoxPredual d q) (γ : BoxEquilibrium d q)

theorem boxMixesAt_operator (hd : BoxTraceDual T P) (hg : ∀ Y D x, GKForm (T Y D x))
    {N : ℕ} {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hm : boxMixesAt P γ N t ε)
    (A : LocalObs (latticeBox d N) q) :
    ‖opExp t (∑ x ∈ latticeBox d N, T (latticeBox d N) (latticeBox d N) x) A -
      ((γ N).mat * A).trace • (1 : LocalObs (latticeBox d N) q)‖ ≤ 2 * (ε * ‖A‖) := by
  let L := ∑ x ∈ latticeBox d N, T (latticeBox d N) (latticeBox d N) x
  have hL : GKForm L := gkForm_sum _ _ fun x _ => hg _ _ x
  refine density_norm_bound _ (mul_nonneg hε (norm_nonneg _)) ?_
  intro ρ
  obtain ⟨σ,hσ⟩ := gkFlow_density (hd N) hL ht ρ
  have h := matrixTraceNorm_pair _ (σ.positive.isHermitian.sub (γ N).positive.isHermitian) A
  rw [hσ] at h
  have hn := h.trans (mul_le_mul_of_nonneg_right (hm ρ) (norm_nonneg A))
  rw [Matrix.sub_mul,Matrix.trace_sub,opExp_dual t L (P N) (hd N)] at hn
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
    ρ.normalized,smul_eq_mul,mul_one]
  exact hn

def boxMean {r N : ℕ} (h : r ≤ N) (A : LocalObs (latticeBox d r) q) : ℂ :=
  ((γ N).mat * regionEmbed (latticeBox_mono h) q A).trace

theorem boxMixesAt_local (hd : BoxTraceDual T P) (hg : ∀ Y D x, GKForm (T Y D x))
    (hq : 1 ≤ q) {r N : ℕ} (h : r ≤ N) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hm : boxMixesAt P γ N t ε) (A : LocalObs (latticeBox d r) q) :
    ‖fullTrajectory T A N h t - boxMean γ h A • (1 : LocalObs (latticeBox d N) q)‖ ≤
      2 * ε * ‖A‖ := by
  have hb := boxMixesAt_operator P γ hd hg ht hε hm (regionEmbed (latticeBox_mono h) q A)
  rw [regionEmbed_norm _ hq,← mul_assoc] at hb
  exact hb

end StationaryStates.Common
