import StationaryStates.Common.Generator

/-! The clock specialization is an equality of linear maps in each picture.
There is no assertion that a given family comes from a semigroup. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Classical

def halfId (ι : Type) [Fintype ι] [DecidableEq ι] : Obs ι :=
  (2 : ℂ)⁻¹ • (1 : Obs ι)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem halfId_star (ι : Type) [Fintype ι] [DecidableEq ι] :
    (halfId ι)ᴴ = halfId ι := by
  simp [halfId]

theorem halfId_sum (A : Obs ι) : halfId ι * A + A * halfId ι = A := by
  simp only [halfId, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  rw [← add_smul, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]

theorem driftEq_clock {V : κ → Obs ι} (hV : KrausComplete V) :
    DriftEq V (halfId ι) := by
  unfold DriftEq
  rw [halfId_star, show (∑ i, (V i)ᴴ * V i) = 1 from hV]
  simpa only [Matrix.one_mul, Matrix.mul_one] using halfId_sum (1 : Obs ι)

theorem genMap_clock (V : κ → Obs ι) :
    genMap V (halfId ι) = krausMap V - LinearMap.id := by
  apply LinearMap.ext
  intro A
  rw [genMap_apply, halfId_star, sub_sub, halfId_sum]
  rfl

theorem preGenMap_clock (V : κ → Obs ι) :
    preGenMap V (halfId ι) = preKrausMap V - LinearMap.id := by
  apply LinearMap.ext
  intro R
  rw [preGenMap_apply, halfId_star, sub_sub, halfId_sum]
  rfl

theorem preGenMap_clock_state {V : κ → Obs ι} (hV : KrausComplete V) (ρ : Density ι) :
    preGenMap V (halfId ι) ρ.mat = (updateState hV ρ).mat - ρ.mat := by
  rw [preGenMap_clock]
  rfl

theorem regionEmbed_halfId {S : Type} [DecidableEq S] {X Y : Finset S}
    (h : X ⊆ Y) (q : ℕ) :
    regionEmbed h q (halfId (Config X q)) = halfId (Config Y q) := by
  rw [halfId, halfId, map_smul, map_one]

end StationaryStates.Common
