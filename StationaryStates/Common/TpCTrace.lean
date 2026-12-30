import StationaryStates.Common.TpCyclic

/-! The local restriction is a scalar multiple of matrix trace, without positivity. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {D : Finset ToricSite} {ω ν : TpMean}

theorem tpCentral_unit (hω : TpCentral D ω) (i j k : Config D 4) (z : ℂ) :
    ω (regionToAmbient (quasiInclusion 2 4) D (Matrix.single i j z)) =
      (Matrix.single i j z).trace *
        ω (regionToAmbient (quasiInclusion 2 4) D (Matrix.single k k 1)) := by
  let ι := regionToAmbient (quasiInclusion 2 4) D
  have hc := tpCentral_region hω (Matrix.single k j 1) (ι (Matrix.single i k z))
  change ω (ι (Matrix.single i k z) * ι (Matrix.single k j 1)) =
    ω (ι (Matrix.single k j 1) * ι (Matrix.single i k z)) at hc
  rw [← map_mul ι,← map_mul ι,Matrix.single_mul_single_same,mul_one] at hc
  rw [hc]
  by_cases he : i = j
  · subst j
    have hs : Matrix.single k k z = z • Matrix.single k k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [Matrix.single_mul_single_same,one_mul,Matrix.trace_single_eq_same,hs,map_smul,
      map_smul,smul_eq_mul]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm he),Matrix.trace_single_eq_of_ne _ _ _ he,
      map_zero,map_zero,zero_mul]

theorem tpCentral_trace (hω : TpCentral D ω) (A : LocalObs D 4) (k : Config D 4) :
    ω (regionToAmbient (quasiInclusion 2 4) D A) =
      A.trace * ω (regionToAmbient (quasiInclusion 2 4) D (Matrix.single k k 1)) := by
  rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum,Matrix.trace_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    tpCentral_unit hω i j k _

/-- Cross multiplication also covers functionals vanishing at the identity. -/
theorem tpCentral_unique (hω : TpCentral D ω) (hν : TpCentral D ν)
    {A : TpAlg} (hA : tpLocal D A) : ω A * ν 1 = ν A * ω 1 := by
  obtain ⟨B,rfl⟩ := hA
  let k : Config D 4 := fun _ => 0
  have hw := tpCentral_trace hω 1 k
  have hv := tpCentral_trace hν 1 k
  rw [map_one] at hw hv
  rw [tpCentral_trace hω B k,tpCentral_trace hν B k,hw,hv]
  ring

end StationaryStates.Common
