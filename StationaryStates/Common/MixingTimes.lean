import StationaryStates.Common.TraceSpectrum

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open scoped ENNReal
variable {d q : ℕ}

abbrev BoxPredual (d q : ℕ) :=
  (N : ℕ) → LocalObs (latticeBox d N) q →ₗ[ℂ] LocalObs (latticeBox d N) q

abbrev BoxEquilibrium (d q : ℕ) :=
  (N : ℕ) → Density (Config (latticeBox d N) q)

def BoxTraceDual (T : FiniteSystem d q) (P : BoxPredual d q) : Prop :=
  ∀ N, IsTraceDual (∑ x ∈ latticeBox d N, T (latticeBox d N) (latticeBox d N) x) (P N)

def boxMixesAt (P : BoxPredual d q) (γ : BoxEquilibrium d q)
    (N : ℕ) (t ε : ℝ) : Prop :=
  ∀ ρ : Density (Config (latticeBox d N) q),
    matrixTraceNorm (opExp t (P N) ρ.mat - (γ N).mat) ≤ ε

/-- The infimum of the empty set of times is infinity. -/
def boxMixTime (P : BoxPredual d q) (γ : BoxEquilibrium d q)
    (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ t : ℝ, ⨅ (_ : 0 ≤ t), ⨅ (_ : boxMixesAt P γ N t ε), ENNReal.ofReal t

def BoxMixing (P : BoxPredual d q) (γ : BoxEquilibrium d q) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ => boxMixTime P γ N ε *
    ENNReal.ofReal ((Real.log (N : ℝ))^(2*d+2) / N)) atTop (𝓝 0)

def BoxMixingRate (P : BoxPredual d q) (γ : BoxEquilibrium d q) (C b α : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ, 0 ≤ t → boxMixesAt P γ N t
    (C * ((latticeBox d N).card : ℝ) ^ b * Real.exp (-α*t))

theorem boxMixTime_le (P : BoxPredual d q) (γ : BoxEquilibrium d q)
    {N : ℕ} {ε t : ℝ} (ht : 0 ≤ t) (h : boxMixesAt P γ N t ε) :
    boxMixTime P γ N ε ≤ ENNReal.ofReal t :=
  iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le h le_rfl))

theorem boxMixTime_lt (P : BoxPredual d q) (γ : BoxEquilibrium d q)
    {N : ℕ} {ε u : ℝ} (h : boxMixTime P γ N ε < ENNReal.ofReal u) :
    ∃ t : ℝ, 0 ≤ t ∧ t < u ∧ boxMixesAt P γ N t ε := by
  simp only [boxMixTime,iInf_lt_iff] at h
  obtain ⟨t,ht,he,hlt⟩ := h
  exact ⟨t,ht,lt_of_not_ge fun hu => hlt.not_ge (ENNReal.ofReal_le_ofReal hu),he⟩

end StationaryStates.Common
