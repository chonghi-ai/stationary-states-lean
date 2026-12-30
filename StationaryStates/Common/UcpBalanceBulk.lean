import StationaryStates.Common.UcpBalanceRegular

/-! A Lemma 7.3. The stationary state and the mixing weight can be chosen
after the radius and dual generator have been fixed. -/
noncomputable section
namespace StationaryStates.Common
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d q : ℕ} [NeZero q]

def balanceInnerRadius (d n : ℕ) := n - 2 * logCutoff n * bulkSteps d n

def entropyAllowance (d q : ℕ) (β S : ℝ) (δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  let Y := latticeBox d n
  let D := latticeBox d (balanceInnerRadius d n)
  balanceAllowance q Y.card (Y \ D).card β S (δ n)

def finiteEntropyBalance (T : FiniteSystem d q) (Γ : BoxEquilibrium d q)
    (b : ℕ → ℝ) (n : ℕ) : Prop :=
  let I := quasiInclusion d q
  let Y := latticeBox d n
  ∃ (J : LocalObs Y q →ₗ[ℂ] LocalObs Y q) (hj : IsTraceDual (interiorSum T n) J)
    (hg : GKForm (interiorSum T n)), J (Γ n).mat = 0 ∧
    ∀ (ν : QuasiLocal d q →L[ℂ] ℂ) (hν : QuasiState ν),
      (∀ X A, ν (latticeGenerator I T (regionToAmbient I X A)) = 0) →
      ∀ (η : ℝ) (hη : 0 < η) (h1 : η ≤ 1),
        let ρ := densityMix (hν.density Y) (Γ n) η hη.le h1
        let σ := gkDensity hj hg ρ
        let E := fun s => ∑ x ∈ bulkInterior d n, observableRate (T Y Y x) (σ s) (Γ n)
        (∀ s : ℝ, 0 ≤ s → (σ s).mat.PosDef) ∧
        (∫ s in (0:ℝ)..1, E s) = relativeEntropy ρ (Γ n) - relativeEntropy (σ 1) (Γ n) ∧
        relativeEntropy ρ (Γ n) - relativeEntropy (σ 1) (Γ n) ≤ b n

variable {T : FiniteSystem d q} (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    (hg : ∀ Y D x, GKForm (T Y D x))
    (β : ℝ) (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hβ : 0 ≤ β) (hΦ : ∀ Z, (Φ Z).IsHermitian) (h0 : Φ ∅ = 0)
    {S : ℝ} (hS : SiteStrength Φ S) (hS₀ : 0 ≤ S)
    {δ : ℕ → ℝ} (hu : QuasiBulk T 1 δ) (hd : BoxDissipation T (gibbsBoxes β Φ hΦ))

include hc hb hg hβ h0 hS hS₀ hu hd in
theorem entropy_balance_bulk :
    ∀ᶠ n : ℕ in atTop, finiteEntropyBalance T (gibbsBoxes β Φ hΦ) (entropyAllowance d q β S δ) n := by
  filter_upwards [hu.2.2] with n hn
  let Y := latticeBox d n
  let r := balanceInnerRadius d n
  let γ := gibbsBoxes β Φ hΦ n
  have hγ : γ.mat.PosDef := boxGibbs_faithful _ _ _
  have hr : r ≤ n := Nat.sub_le _ _
  obtain ⟨J,hj,hp⟩ := traceDual_sum_exists γ (bulkInterior d n) (T Y Y)
    (fun x hx => (hd n x (ambientInterior_sub d n hx)).1)
  refine ⟨J,hj,interiorSum_gk hg n,hp,?_⟩
  intro ν hν hs η hη h1 ρ σ E
  obtain ⟨a,ha,hlo⟩ := density_positive_scalar γ hγ
  have hρ : ρ.mat.PosDef := densityMix_posDef _ γ η hη.le h1 hlo ha hη
  have hσ (s : ℝ) (hs : 0 ≤ s) : (σ s).mat.PosDef :=
    gkDensity_posDef hj (interiorSum_gk hg n) ρ γ hρ hγ hp hs
  have hf := balance_discrepancy_of_bulk η hη.le h1 hc hb hg hj hν γ hp hr (δ := δ n)
    (fun A => by
      simpa only [one_mul] using (hn.2.2.2 A).2 ν hν.norm_le_one hs 1 ⟨zero_le_one,le_rfl⟩)
  exact ⟨hσ,gkDensity_sum_integrated hj (interiorSum_gk hg n) ρ γ hρ hγ hp
    (bulkInterior d n) (T Y Y) rfl zero_le_one,
    balance_relative_bound β Φ _ ρ (σ 1) hβ hΦ h0 hS hS₀ hρ (hσ _ zero_le_one) (hu.1 n) hf⟩

end StationaryStates.Common
