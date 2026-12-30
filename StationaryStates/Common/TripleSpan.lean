import StationaryStates.Batch19

/-! Tensor products on a finite cover by disjoint regions. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Kronecker

variable {Ω : Type} [DecidableEq Ω] {X Z Y : Finset Ω}

/-- A matrix with one specified entry factors over complementary regions. -/
theorem single_region_split (h : X ⊆ Y) (g : Z ⊆ Y) (hz : Z = Y \ X) (q : ℕ)
    (i j : Config Y q) (c : ℂ) :
    Matrix.single i j c =
      regionEmbed h q (Matrix.single (restrictCfg h i) (restrictCfg h j) c) *
      regionEmbed g q (Matrix.single (restrictCfg g i) (restrictCfg g j) 1) := by
  subst Z
  let e := splitCfg h q
  rw [regionEmbed_sdiff h]
  change _ = fromCoords e (Matrix.single (e i).1 (e j).1 c ⊗ₖ (1 : LocalObs (Y \ X) q)) *
    fromCoords e ((1 : LocalObs X q) ⊗ₖ Matrix.single (e i).2 (e j).2 (1 : ℂ))
  rw [← map_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.single_kronecker_single, mul_one]
  apply Matrix.ext
  intro a b
  change Matrix.single i j c a b = Matrix.single (e i) (e j) c (e a) (e b)
  simp only [Matrix.single_apply, e.injective.eq_iff]

/-- No coordinate or nonemptiness assumptions on the remainder are necessary. -/
theorem triple_span (h : X ⊆ Y) (g : Z ⊆ Y) (hd : Disjoint X Z) (q : ℕ) :
    Submodule.span ℂ {D : LocalObs Y q | ∃ (A : LocalObs X q) (B : LocalObs Z q)
      (C : LocalObs (Y \ (X ∪ Z)) q), D = regionEmbed h q A * regionEmbed g q B *
        regionEmbed (show Y \ (X ∪ Z) ⊆ Y from Finset.sdiff_subset) q C} = ⊤ := by
  have hu : X ∪ Z ⊆ Y := Finset.union_subset h g
  have hx : X ⊆ X ∪ Z := Finset.subset_union_left
  have hz : Z ⊆ X ∪ Z := Finset.subset_union_right
  have he : Z = (X ∪ Z) \ X := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ha => ⟨Or.inr ha, fun ha' => Finset.disjoint_left.mp hd ha' ha⟩,
      fun ha => ha.1.resolve_left ha.2⟩
  apply top_unique
  intro D _
  rw [Matrix.matrix_eq_sum_single D]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  apply Submodule.subset_span
  rw [single_region_split hu Finset.sdiff_subset rfl q i j,
    single_region_split hx hz he q, map_mul, regionEmbed_trans, regionEmbed_trans]
  exact ⟨_, _, _, rfl⟩

end StationaryStates.Common
