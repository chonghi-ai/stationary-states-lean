import StationaryStates.Batch03

/-! A finite family gives two sums of the single-operator transitions of Batch 01.
Only the unit, trace and density conclusions need the completeness equation. -/

noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Heisenberg action on observables. -/
def krausMap (V : κ → Obs ι) : Obs ι →ₗ[ℂ] Obs ι :=
  ∑ i, transition (V i)

/-- Schrödinger action on arbitrary matrices. -/
def preKrausMap (V : κ → Obs ι) : Obs ι →ₗ[ℂ] Obs ι :=
  ∑ i, preTransition (V i)

theorem krausMap_apply (V : κ → Obs ι) (A : Obs ι) :
    krausMap V A = ∑ i, (V i)ᴴ * A * V i := by
  rw [krausMap, LinearMap.sum_apply]
  rfl

theorem preKrausMap_apply (V : κ → Obs ι) (R : Obs ι) :
    preKrausMap V R = ∑ i, V i * R * (V i)ᴴ := by
  rw [preKrausMap, LinearMap.sum_apply]
  rfl

/-- No completeness or positivity is needed for trace duality. -/
theorem krausMap_dual (V : κ → Obs ι) : IsTraceDual (krausMap V) (preKrausMap V) := by
  intro R A
  rw [preKrausMap, krausMap, LinearMap.sum_apply, LinearMap.sum_apply,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl (fun i _ => transition_dual (V i) R A)

theorem preKrausMap_posSemidef (V : κ → Obs ι) {R : Obs ι} (hR : R.PosSemidef) :
    (preKrausMap V R).PosSemidef := by
  rw [preKrausMap_apply]
  exact Matrix.posSemidef_sum _ (fun i _ => hR.mul_mul_conjTranspose_same (V i))

variable {V : κ → Obs ι}

/-- The sole normalization hypothesis on the operators. -/
def KrausComplete (V : κ → Obs ι) : Prop := (∑ i, (V i)ᴴ * V i) = 1

theorem krausMap_one (hV : KrausComplete V) : krausMap V 1 = 1 := by
  rw [krausMap_apply]
  simp only [Matrix.mul_one]
  exact hV

theorem preKrausMap_trace (hV : KrausComplete V) (R : Obs ι) :
    (preKrausMap V R).trace = R.trace := by
  simpa only [krausMap_one hV, Matrix.mul_one] using krausMap_dual V R 1

/-- The two obligations for a density are discharged by the preceding theorems. -/
def updateState (hV : KrausComplete V) (ρ : Density ι) : Density ι where
  mat := preKrausMap V ρ.mat
  positive := preKrausMap_posSemidef V ρ.positive
  normalized := (preKrausMap_trace hV ρ.mat).trans ρ.normalized

end StationaryStates.Common
