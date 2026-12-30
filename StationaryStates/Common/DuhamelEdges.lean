import StationaryStates.Common.NearDuhamel
import StationaryStates.Common.OrderProbe

/-! Empty near or far sets, and a noncommuting integral with a known exact value. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {Ω ι : Type} [DecidableEq Ω] {X Y : Finset Ω} {h : X ⊆ Y} {q : ℕ}
variable (I : Finset ι) (D : ι → Finset Ω) (hD : ∀ i, D i ⊆ Y)
variable (T : ι → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
variable {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q}

variable (hT : ∀ i ∈ I, BoxSupported (hD i) (T i))
variable (hQ : BoxSupported h Q) (h1 : Q 1 = 0)

include hD hT hQ h1

theorem duhamel_no_near (hd : ∀ i ∈ I, Disjoint X (D i)) (s : ℝ)
    (B : LocalObs (Y \ X) q) :
    Q (opExp s (∑ i ∈ I, T i)
      (regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q B)) = 0 := by
  have he : I.filter (fun i => ¬ Disjoint X (D i)) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun hi => hi.2 (hd i hi.1)
  have e := duhamel_near I D hD T hT hQ h1 s B
  dsimp only at e
  rw [he, Finset.sum_empty] at e
  exact e

theorem duhamel_no_far (hn : ∀ i ∈ I, ¬ Disjoint X (D i)) (s : ℝ)
    (B : LocalObs (Y \ X) q) :
    let A := regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q B
    let U := ∑ i ∈ I, T i
    Q (opExp s U A) = ∑ i ∈ I, ∫ u in (0 : ℝ)..s, Q (T i (opExp u U A)) := by
  have e := duhamel_near I D hD T hT hQ h1 s B
  have hf : I.filter (fun i => ¬ Disjoint X (D i)) = I := Finset.filter_eq_self.mpr hn
  simpa only [hf, (farSum_empty I D T X hn s).1, opExp_of_zero, LinearMap.id_apply] using e

omit hD hT hQ h1 in
theorem order_integral :
    (∫ u in (0 : ℝ)..3, opExp (3 - u) orderL ((orderL - orderM) (opExp u orderM 1))) =
      (3 : ℂ) • (orderL 1 - orderM 1) := by
  rw [← opExp_duhamel, opExp_square_zero _ _ order_square_zero.1,
    opExp_square_zero _ _ order_square_zero.2, add_sub_add_left_eq_sub, smul_sub,
    Complex.ofReal_ofNat]

end StationaryStates.Common
