import StationaryStates.Common.UcpDefectProposition
import StationaryStates.Common.OrbitHalfShift
import StationaryStates.Common.KmsEntireSpin
import StationaryStates.Common.KmsInvariance
import StationaryStates.Common.OrbitClockLimits

/-! Local characterization of thermal states for both samplers.
The finite-dimensional estimate is isolated from the KMS limit argument. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)
    (θ : ℝ) (hθ : 0 < θ) (h0 : Φ ∅ = 0)
    {ν : QuasiLocal d q →L[ℂ] ℂ}

include hβ hκ hF in
theorem outerSpin_half (Y : Finset (Fin d → ℤ)) (y : Fin d → ℤ) (hy : y ∈ Y) :
    BoxHalfEstimate β κ (boxHamiltonian Y q Φ) (boxHamiltonian_hermitian Y q Φ hΦ)
      (outerSpin F hy) := by
  intro σ hσ a r
  rw [boxEntropyProduction,← timePreGen_eq_boxPreGen β κ hκ]
  exact proposition53_half β κ hβ hκ _ _ _ (fun b => regionEmbed_hermitian _ q _ (hF y b))
    σ hσ a r

include hβ hq hR hr htr hf hF

theorem DenseKMS.lindblad_site
    (h : DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν) :
    QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ν :=
  kms_lindblad_site β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF
    (h.gaussian (thermalAction_lattice Φ hΦ hq R hr hR htr))

theorem DenseKMS.clock_site (hθ' : 0 ≤ θ)
    (h : DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν) :
    QuasiSiteStationary (clockSystem q β κ hκ Φ hΦ F θ) ν :=
  kms_clock_site β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ' hF
    (h.gaussian (thermalAction_lattice Φ hΦ hq R hr hR htr))

include hd hgen

theorem translated_lindblad_iff_denseKMS (hν : QuasiState ν) :
    QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ν ↔
      DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν :=
  ⟨fun h => (translated_half_shift β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF
    hν h (outerSpin_half β κ hβ hκ Φ hΦ F hF)).denseKMS hν hκ hΦ R hr hR htr hF hgen,
    DenseKMS.lindblad_site β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF⟩

include hθ h0 in
theorem translated_clock_iff_denseKMS (hν : QuasiState ν) :
    QuasiSiteStationary (clockSystem q β κ hκ Φ hΦ F θ) ν ↔
      DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν :=
  (translated_site_stationary β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ h0 hF ν).trans
    (translated_lindblad_iff_denseKMS β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen hν)

end StationaryStates.Common
