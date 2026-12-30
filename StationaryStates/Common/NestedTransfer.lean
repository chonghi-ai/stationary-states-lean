import StationaryStates.Common.OrbitMarginalLimit
import StationaryStates.Common.NestedComparison

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q]
    (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {R j : ℕ}
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)
    (e : ℕ → ℝ) (c : ℝ)
def NestedEntropyBound (R : ℕ) : Prop :=
  ∀ (D Y : Finset (Fin d → ℤ)), D ⊆ Y → ∀ x ∈ D, ∀ j : ℕ, R+1 ≤ j →
    (∀ y ∈ Y \ D, (j : ℝ) ≤ dist y x) →
    nestedEntropy T β Φ D (hμ.density D) x - 2 * (c * Y.card) * e (j-R) ≤
      nestedEntropy T β Φ Y (hμ.density Y) x

def NestedLogMonotone : Prop :=
  ∀ (D Y : Finset (Fin d → ℤ)) (h : D ⊆ Y) (x : Fin d → ℤ), x ∈ D →
    ∀ (ρ : Density (Config D q)) (σ : Density (Config Y q)),
      restrictState h σ = ρ → ρ.mat.PosDef → σ.mat.PosDef → 0 ≤ nestedLogTerm T h ρ σ x

def EntropySize : Prop :=
  ∀ (Y : Finset (Fin d → ℤ)), Y.Nonempty →
    let M := (hμ.density Y).mat
    letI : CStarAlgebra (LocalObs Y q) := {}
    M.PosDef ∧
    (∀ Z ⊆ Y.powerset, β * ‖∑ U ∈ Z, ambientInteraction Φ Y U‖ ≤ c * Y.card / 2) ∧
      realOscillation (cfc Real.log M + β • boxHamiltonian Y q Φ) ≤ c * Y.card

theorem nestedEntropy_transfer (hβ : 0 ≤ β) (hp : 0 ≤ c)
    (hS : SystemSupport T) (h1 : SystemKillsOne T) (hc : SystemCompatible T)
    (hl : SystemLocality T e) (he : ∀ n, 0 ≤ e n) (hm : Antitone e) (hr : InteractionRange Φ R)
    (hlog : NestedLogMonotone T) (hs : EntropySize β Φ hμ c) :
    NestedEntropyBound T β Φ hμ e c R := by
  intro D Y h x hx j hj hd
  have hn := (hs D ⟨x,hx⟩).1
  obtain ⟨hY,hH,hX⟩ := hs Y ⟨x,h hx⟩
  refine nestedEntropy_comparison T β Φ hβ hS h1 hc hl he hm hr h hx hj hd _ _
    ?_ (hlog D Y h x hx _ _ (hμ.density_restrict h) hn hY) (by positivity) hX ?_
  · intro A
    rw [hμ.density_pair,hμ.density_pair,regionToAmbient_comp _ quasiInclusion_comp]
  · rw [nestedEnergy_sum]
    exact hH _ Finset.sdiff_subset

theorem entropySize_midpoint {ν ω : QuasiLocal d q →L[ℂ] ℂ}
    (hν : QuasiState ν) (hω : QuasiState ω) (hβ : 0 ≤ β)
    (h0 : Φ ∅ = 0) {S : ℝ} (hs : 0 ≤ S) (hS : SiteStrength Φ S)
    (hw : ∀ Y : Finset (Fin d → ℤ), gibbsLowerWeight q Y.card β S • (1 : LocalObs Y q) ≤ (hω.density Y).mat) :
    EntropySize β Φ (hν.midpoint hω) (gibbsVolumeRate q β S + 1) := by
  intro Y hy
  obtain ⟨hY,_,_,hH,hX⟩ := midpoint_size β hβ Φ h0 hs hS hν hω Y hy (hw Y)
  exact ⟨hY,hH,hX⟩

end StationaryStates.Common
