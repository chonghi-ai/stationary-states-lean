import StationaryStates.Common.OrbitToricClassification
import StationaryStates.Common.OrbitToricCouplings

/-! Star and plaquette formulas in the order of B Corollary 2.4 and
the four-Pauli sampling example. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

theorem toricStar_formula (x : ToricSite) :
    let D := ({x,x - toricE false,x - toricE true} : Finset ToricSite)
    let X := fun y j => toricEdge D y j true
    toricInteraction D =
      -(X x false * X x true * X (x-toricE false) false * X (x-toricE true) true) := by
  intro D X
  rw [toricInteraction_term (show toricSupport true x = D from rfl)]
  change -(X x false * X (x-toricE false) false * (X x true * X (x-toricE true) true)) = _
  have hc : Commute (X (x-toricE false) false) (X x true) := toricEdge_same ..
  rw [← mul_assoc,hc.right_comm]

theorem toricFace_formula (x : ToricSite) :
    let D := ({x,x + toricE false,x + toricE true} : Finset ToricSite)
    let Z := fun y j => toricEdge D y j false
    toricInteraction D =
      -(Z x false * Z x true * Z (x+toricE false) true * Z (x+toricE true) false) := by
  intro D Z
  have he : toricSupport false x = D := by
    change insert x (insert (x+toricE true) {x+toricE false}) =
      insert x (insert (x+toricE false) {x+toricE true})
    rw [Finset.pair_comm]
  rw [toricInteraction_term he]
  change -(Z x false * Z (x+toricE true) false * (Z x true * Z (x+toricE false) true)) = _
  have hc : Commute (Z (x+toricE true) false) (Z x true * Z (x+toricE false) true) :=
    (toricEdge_same ..).mul_right (toricEdge_same ..)
  rw [hc.right_comm,← mul_assoc]

theorem toricPauli_sampler (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (θ : ℝ) (hθ : 0 < θ) (hPP : ToricPPUnique (2*β)) :
    let L := lindbladSystem 4 β κ hκ toricInteraction toricInteraction_hermitian toricCouplings
    let C := clockSystem 4 β κ hκ toricInteraction toricInteraction_hermitian toricCouplings θ
    ∃ ω, EntireKMS β (thermalLimit (quasiInclusion 2 4) toricInteraction) ω ∧
      ToricSamplerConclusion L ω ∧ ToricSamplerConclusion C ω := by
  obtain ⟨ω,hw,hL,hC⟩ := corollaryB24 β κ hβ hκ toricCouplings toricCouplings_translates
    toricCouplings_hermitian toricCouplings_generate θ hθ hPP
  exact ⟨ω,(hw ω).mpr rfl,hL,hC⟩

end StationaryStates.Common
