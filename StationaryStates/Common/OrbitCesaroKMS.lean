import StationaryStates.Common.OrbitCesaroCluster
import StationaryStates.Common.OrbitDecayKMS
import StationaryStates.Common.OrbitProductInvariant

/-! B Corollary 2.2. Uniqueness of the KMS state suffices for
convergence of the time averages of every state. The theorem has no
translation-invariance premise and gives both weak-star and scalar forms. -/
open Filter Topology MeasureTheory
noncomputable section
namespace StationaryStates.Common
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q} (hp : QuasiDynamics T P)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)

variable {β : ℝ} {τ : QuasiLocal d q → ℝ → QuasiLocal d q}
    (hkms : ∀ μ, QuasiStationary T μ ↔ DenseKMS β τ μ)

theorem quasiCesaro_scalar {ω : QuasiLocal d q →L[ℂ] ℂ}
    (hl : Tendsto (quasiCesaroWeak hp hν) atTop (𝓝 (StrongDual.toWeakDual ω)))
    (A : QuasiLocal d q) :
    Tendsto (fun u : ℝ => u⁻¹ • (∫ t in (0 : ℝ)..u, ν (P t A))) atTop (𝓝 (ω A)) := by
  apply ((quasiWeak_eval A).continuousAt.tendsto.comp hl).congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  exact quasiCesaro_apply hp hν A hu

include hkms

theorem quasi_cesaro_kms (huniq : ∃! ω, DenseKMS β τ ω) :
    ∃ ω, DenseKMS β τ ω ∧ QuasiStationary T ω ∧
      (∀ μ, QuasiStationary T μ → μ = ω) ∧
      ∀ ν (hν : QuasiState ν),
        Tendsto (quasiCesaroWeak hp hν) atTop (𝓝 (StrongDual.toWeakDual ω)) ∧
          ∀ A, Tendsto (fun u : ℝ => u⁻¹ • (∫ t in (0 : ℝ)..u, ν (P t A))) atTop (𝓝 (ω A)) := by
  obtain ⟨ω,hw,hu⟩ := huniq
  have hs : ∀ μ, QuasiStationary T μ → μ = ω := fun μ h => hu μ ((hkms μ).mp h)
  exact ⟨ω,hw,(hkms ω).mpr hw,hs,fun _ hn =>
    ⟨quasiCesaro_limit hp hn hs,quasiCesaro_scalar hp hn (quasiCesaro_limit hp hn hs)⟩⟩

theorem quasi_cesaro_iff :
    (∃! ω, DenseKMS β τ ω) ↔
      ∃ ω, ∀ ν (hν : QuasiState ν),
        Tendsto (quasiCesaroWeak hp hν) atTop (𝓝 (StrongDual.toWeakDual ω)) := by
  constructor
  · intro hu
    obtain ⟨ω,_,_,_,hl⟩ := quasi_cesaro_kms hp hkms hu
    exact ⟨ω,fun ν hn => (hl ν hn).1⟩
  · rintro ⟨ω,hw⟩
    obtain ⟨μ,hm,_⟩ := quasiState_invariant_exists d q
    refine ⟨ω,(hkms _).mp (quasiCesaro_cluster hp hm (hw μ hm).mapClusterPt),?_⟩
    intro ρ hρ
    have hs := (hp.2.2.2.2.2.2.2.2 ρ).mp ((hkms ρ).mpr hρ).2
    ext A
    apply tendsto_nhds_unique _ (quasiCesaro_scalar hp hρ.1 (hw ρ hρ.1) A)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with u hu
    have he : (∫ t in (0 : ℝ)..u, ρ (P t A)) = ∫ _ in (0 : ℝ)..u, ρ A := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hu.le]
      exact fun t ht => hs t ht.1 A
    rw [he,intervalIntegral.integral_const,sub_zero,smul_smul,inv_mul_cancel₀ hu.ne',one_smul]

end StationaryStates.Common
