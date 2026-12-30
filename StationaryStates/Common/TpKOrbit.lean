import StationaryStates.Common.TpKBox
import StationaryStates.Common.TpKExp

/-! The defect phase multiplies U on the right. The real orbit stabilizes exactly. -/
noncomputable section
namespace StationaryStates.Common
open NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

theorem tpK_phase (D : Finset ToricSite) (t : ℝ) :
    thermalPhase (quasiInclusion 2 4) toricInteraction D t =
      exp ((Complex.I * (t : ℂ)) • tpKH D) := by
  let +nondep : NormedAlgebra ℚ TpAlg := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (LocalObs D 4) := .restrictScalars ℚ ℂ _
  have hc : Continuous (regionToAmbient (quasiInclusion 2 4) D) :=
    (regionToAmbient (quasiInclusion 2 4) D).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  rw [thermalPhase, relativePhase_eq, map_exp _ hc, map_smul, tpKH_eq]

theorem tpK_finite {D : Finset ToricSite} {U G : TpAlg}
    (hg : Commute G (tpKH D)) (hm : U * (G + tpKH D) = tpKH D * U) (t : ℝ) :
    thermalFinite (quasiInclusion 2 4) toricInteraction D U t =
      U * exp ((Complex.I * (t : ℂ)) • G) := by
  let +nondep : NormedAlgebra ℚ TpAlg := .restrictScalars ℚ ℂ _
  let c := Complex.I * (t : ℂ)
  have he : U * (c • (G + tpKH D)) = (c • tpKH D) * U := by
    rw [mul_smul_comm, hm, smul_mul_assoc]
  have hc := thermalPhase_cancel (quasiInclusion 2 4) toricInteraction D (-t)
  rw [neg_neg, tpK_phase] at hc
  rw [thermalFinite, tpK_phase, ← tpK_exp_move he, smul_add,
    exp_add_of_commute ((hg.smul_left c).smul_right c), mul_assoc, mul_assoc, hc, mul_one]

variable {i j : TpIndex} {U : TpAlg}

theorem tpPair_finite (hp : TpPair i j U) {D : Finset ToricSite}
    (hi : tpSupp i ⊆ D) (hj : tpSupp j ⊆ D) (t : ℝ) :
    thermalFinite (quasiInclusion 2 4) toricInteraction D U t =
      U * exp ((Complex.I * (t : ℂ)) • (2 : ℂ) • (tpS i + tpS j)) :=
  tpK_finite (((tpKH_commute D i).add_left (tpKH_commute D j)).smul_left _)
    (tpKH_move hp hi hj) t

theorem tpPair_orbit (hp : TpPair i j U) (t : ℝ) :
    thermalLimit (quasiInclusion 2 4) toricInteraction U t =
      U * exp ((Complex.I * (t : ℂ)) • (2 : ℂ) • (tpS i + tpS j)) := by
  apply Tendsto.limUnder_eq
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (tpSupp i), eventually_ge_atTop (tpSupp j)] with D hi hj
  exact tpPair_finite hp hi hj t

theorem tpK_differentiable (U G : TpAlg) :
    Differentiable ℂ (fun z : ℂ => U * exp ((Complex.I * z) • G)) := by
  have hd : Differentiable ℂ (exp : TpAlg → TpAlg) :=
    fun x => (exp_analytic (𝕂 := ℂ) x).differentiableAt
  exact (differentiable_const U).mul (hd.comp
    (show Differentiable ℂ (fun z : ℂ => (Complex.I * z) • G) by fun_prop))

theorem tpPair_kms {β : ℝ} {ω : TpMean} (h : tpThermal β ω)
    (hp : TpPair i j U) (X : TpAlg) :
    ω (X * (U * exp (-(β : ℂ) • (2 : ℂ) • (tpS i + tpS j)))) = ω (U * X) := by
  let G := (2 : ℂ) • (tpS i + tpS j)
  let F := fun z : ℂ => U * exp ((Complex.I * z) • G)
  have h0 : F 0 = U := by
    rw [show F 0 = U * exp ((Complex.I * 0) • G) from rfl, mul_zero, zero_smul,
      exp_zero, mul_one]
  have hr (t : ℝ) :
      thermalLimit (quasiInclusion 2 4) toricInteraction (F 0) t = F t := by
    rw [h0]
    exact tpPair_orbit hp t
  have hk := h.2 X F (tpK_differentiable U G) hr
  rw [h0] at hk
  unfold F at hk
  rwa [mul_left_comm Complex.I _ Complex.I, Complex.I_mul_I, mul_neg_one] at hk

end StationaryStates.Common
