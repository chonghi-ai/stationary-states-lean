import StationaryStates.Common.TpLocalUnique
import StationaryStates.Common.TpGPath
import StationaryStates.Common.TpKExchange

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

theorem tpBox_exterior (N : ℕ) : TpExterior (latticeBox 2 N) :=
  fun {_} ho K => tpOutside_pair ho K

theorem tpKms_unique {β : ℝ} (hb : 0 < β) {ω ν : TpMean}
    (hw : EntireKMS β (thermalLimit (quasiInclusion 2 4) toricInteraction) ω)
    (hv : EntireKMS β (thermalLimit (quasiInclusion 2 4) toricInteraction) ν) : ω = ν :=
  tpGlobal_unique hb tpBox_exterior hw.1.1 hv.1.1
    (fun {_ _ _} hp A => tpPair_exchange hw hp A)
    (fun {_ _ _} hp A => tpPair_exchange hv hp A)

/-- The uniqueness premise used by Batch 384, now a consequence. -/
theorem tpProjector_unique {β : ℝ} (hb : 0 < β) : ToricPPUnique (2*β) :=
  fun μ ν hμ hν => tpKms_unique hb ((toric_temperature β μ).mpr hμ)
    ((toric_temperature β ν).mpr hν)

theorem tpKms_existsUnique {β : ℝ} (hb : 0 < β) :
    ∃! ω, EntireKMS β (thermalLimit (quasiInclusion 2 4) toricInteraction) ω :=
  toricUnique β hb (tpProjector_unique hb)

variable {α : Type} [Fintype α] (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (F : (x : ToricSite) → α → LocalObs {x} 4)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)
    (θ : ℝ) (hθ : 0 < θ)

include hβ hf hF hgen hθ in
theorem corollaryB24_internal :
    let τ := thermalLimit (quasiInclusion 2 4) toricInteraction
    ∃ ω, (∀ μ, EntireKMS β τ μ ↔ μ = ω) ∧
      ToricSamplerConclusion (lindbladSystem 4 β κ hκ toricInteraction toricInteraction_hermitian F) ω ∧
      ToricSamplerConclusion (clockSystem 4 β κ hκ toricInteraction toricInteraction_hermitian F θ) ω :=
  corollaryB24 β κ hβ hκ F hf hF hgen θ hθ (tpProjector_unique hβ)

end StationaryStates.Common
