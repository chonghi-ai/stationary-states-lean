import StationaryStates.Common.OrbitClockTests
import StationaryStates.Common.StepDecay
import StationaryStates.Common.KmsDriftPair

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory
variable {d q : ℕ} [NeZero q] {β : ℝ} {τ : QuasiLocal d q → ℝ → QuasiLocal d q}
    {ω : QuasiLocal d q →L[ℂ] ℂ}

theorem GaussianKMS.sandwich (h : GaussianKMS β τ ω) (ht : ThermalAction τ)
    {κ : ℝ} (hκ : 0 < κ) (B A : QuasiLocal d q)
    (hp : ∀ s, GaussianPair β τ (flowJump (-3*β) κ τ B s) (flowJump β κ τ B s)) :
    ω (∫ s, gaussianKernel s • flowSandwich β κ τ B A s) =
      ω ((∫ s, gaussianKernel s • (flowJump (-3*β) κ τ B s * star (flowJump β κ τ B s))) * A) := by
  let m := (ContinuousLinearMap.mul ℂ (QuasiLocal d q)).flip A
  have hg := flowShiftK_integrable β κ hκ τ ht.1 ht.2.1 B
  have hf := flowSandwich_integrable β κ hκ τ ht.1 ht.2.1 B A
  refine (ω.integral_comp_comm hf).symm.trans (Eq.trans ?_ ((ω.comp m).integral_comp_comm hg))
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [map_smul,map_smul,ContinuousLinearMap.comp_apply,flowSandwich,h.move ht (hp s),← mul_assoc]
  rfl

theorem GaussianKMS.flow_zero (h : GaussianKMS β τ ω) (ht : ThermalAction τ)
    {κ : ℝ} (hκ : 0 < κ) {α : Type} [Fintype α] (G : α → QuasiLocal d q)
    (hj : ∀ a s, GaussianPair β τ (flowJump (-3*β) κ τ (G a) s) (flowJump β κ τ (G a) s))
    (hk : GaussianPair β τ (flowShiftK β κ τ G) (flowK β κ τ G)) (A : QuasiLocal d q) :
    ω (flowLindblad β κ τ G A) = 0 := by
  rw [flowLindblad,map_sub,map_sub,h.move ht hk A,flowShiftK,sub_mul,map_sub,Finset.sum_mul,
    map_sum,map_sum,sub_eq_zero]
  congr 1
  exact Finset.sum_congr rfl fun a _ => h.sandwich ht hκ (G a) A (hj a)

section Model
variable {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)
    (hF : ∀ x a, (F x a).IsHermitian)
    (x : Fin d → ℤ)
include hβ hq hR hr htr hf hF

theorem kms_lindblad_site (h : GaussianKMS β (thermalLimit (quasiInclusion d q) Φ) ω) :
    QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ω := by
  intro y A
  rw [siteLimit_formula β κ hβ hκ Φ hΦ F hq R hR hr htr hf y A]
  exact h.flow_zero (thermalAction_lattice Φ hΦ hq R hr hR htr) hκ _
    (infinite_jump_pair β κ hκ Φ hΦ F hq R hR hr htr y)
    (infinite_drift_pair β κ hκ Φ hΦ F hq R hR hr htr hF y) A

include hθ in
theorem kms_clock_site (h : GaussianKMS β (thermalLimit (quasiInclusion d q) Φ) ω) :
    QuasiSiteStationary (clockSystem q β κ hκ Φ hΦ F θ) ω := by
  intro y A
  have hl := kms_lindblad_site β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF h y
  rw [translated_clock_limit β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ y,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
    map_sub,ambientExp_invariant_of_generator _ ω hl θ A,sub_self]

end Model

end StationaryStates.Common
