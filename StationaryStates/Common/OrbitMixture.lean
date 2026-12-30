import StationaryStates.Common.OrbitDensity
import StationaryStates.Common.OrbitClockTests

/-! Midpoint regularization of an arbitrary state by a locally faithful
state. Positivity, lower bounds and stationarity are all preserved. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q]

def midpointState (ν ω : QuasiLocal d q →L[ℂ] ℂ) : QuasiLocal d q →L[ℂ] ℂ :=
  (1/2 : ℝ) • (ν + ω)

variable {ν ω : QuasiLocal d q →L[ℂ] ℂ}

theorem midpointState_apply (A : QuasiLocal d q) :
    midpointState ν ω A = (1/2 : ℝ) • (ν A + ω A) := rfl

theorem QuasiState.midpoint (hν : QuasiState ν) (hω : QuasiState ω) :
    QuasiState (midpointState ν ω) := by
  constructor
  · rw [midpointState_apply, hν.1, hω.1, Complex.real_smul]
    norm_num
  · intro A
    rw [midpointState_apply]
    exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (add_nonneg (hν.2 _) (hω.2 _))

theorem QuasiState.midpoint_matrix (hν : QuasiState ν) (hω : QuasiState ω)
    (X : Finset (Fin d → ℤ)) :
    ((hν.midpoint hω).density X).mat =
      (1/2 : ℝ) • ((hν.density X).mat + (hω.density X).mat) := by
  ext i j
  rfl

theorem QuasiState.midpoint_lower (hν : QuasiState ν) (hω : QuasiState ω)
    (X : Finset (Fin d → ℤ)) {c : ℝ}
    (h : c • (1 : LocalObs X q) ≤ (hω.density X).mat) :
    (c/2) • (1 : LocalObs X q) ≤ ((hν.midpoint hω).density X).mat := by
  rw [hν.midpoint_matrix hω, show c/2 = (1/2 : ℝ)*c by ring, mul_smul]
  exact smul_le_smul_of_nonneg_left
    (h.trans (le_add_of_nonneg_left (hν.density X).positive.nonneg)) (by norm_num)

theorem QuasiSiteStationary.midpoint {T : FiniteSystem d q}
    (hν : QuasiSiteStationary T ν) (hω : QuasiSiteStationary T ω) :
    QuasiSiteStationary T (midpointState ν ω) := by
  intro x B
  rw [midpointState_apply,hν,hω,add_zero,smul_zero]

theorem midpoint_generator {T : FiniteSystem d q}
    (hν : ∀ X A, ν (latticeGenerator (quasiInclusion d q) T
      (regionToAmbient (quasiInclusion d q) X A)) = 0)
    (hω : ∀ X A, ω (latticeGenerator (quasiInclusion d q) T
      (regionToAmbient (quasiInclusion d q) X A)) = 0) :
    ∀ X A, midpointState ν ω (latticeGenerator (quasiInclusion d q) T
      (regionToAmbient (quasiInclusion d q) X A)) = 0 := by
  intro X A
  rw [midpointState_apply,hν,hω,add_zero,smul_zero]

end StationaryStates.Common
