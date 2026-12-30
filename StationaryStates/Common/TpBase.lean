import StationaryStates.Batch384

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

abbrev TpIndex := Bool × ToricSite
abbrev TpAlg := QuasiLocal 2 4
abbrev TpMean := TpAlg →L[ℂ] ℂ

def tpSupp (i : TpIndex) := toricSupport i.1 i.2

def tpS (i : TpIndex) : TpAlg :=
  regionToAmbient (quasiInclusion 2 4) (tpSupp i) (toricWord (tpSupp i) i.1 i.2)

def tpLocal (D : Finset ToricSite) (A : TpAlg) : Prop :=
  ∃ B, regionToAmbient (quasiInclusion 2 4) D B = A

def tpEdge (x : ToricSite) (j b : Bool) : TpAlg :=
  regionToAmbient (quasiInclusion 2 4) {x} (toricEdge {x} x j b)

/-- A local involution with exactly two specified defects. -/
def TpPair (i j : TpIndex) (U : TpAlg) : Prop :=
  i ≠ j ∧ (∃ D, tpLocal D U) ∧ U*U = 1 ∧ U*tpS i = -(tpS i*U) ∧
    U*tpS j = -(tpS j*U) ∧ ∀ k, k ≠ i → k ≠ j → Commute U (tpS k)

def tpThermal (β : ℝ) (ω : TpMean) :=
  EntireKMS β (thermalLimit (quasiInclusion 2 4) toricInteraction) ω

def tpT (β : ℝ) : ℝ := (Real.exp (2*β)-1)/(Real.exp (2*β)+1)

def tpW (β : ℝ) (i : TpIndex) : TpAlg := 1 - (tpT β : ℂ) • tpS i

def TpCentral (D : Finset ToricSite) (ω : TpMean) : Prop :=
  ∀ x ∈ D, ∀ j b, ∀ A : TpAlg, ω (A * tpEdge x j b) = ω (tpEdge x j b * A)

def TpCover (D : Finset ToricSite) (K : Finset TpIndex) : Prop :=
  ∀ i, ¬Disjoint D (tpSupp i) → i ∈ K

end StationaryStates.Common
