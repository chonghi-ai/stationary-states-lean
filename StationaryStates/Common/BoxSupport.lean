import StationaryStates.Batch19

/-! A L847–849 and B L1512–1514, restricted to one ambient finite region.
In the second clause the left argument comes only from the inner algebra. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {Ω : Type} [DecidableEq Ω] {X Z Y W : Finset Ω} {q : ℕ}
variable {h : X ⊆ Y} {g : Z ⊆ Y} {k : W ⊆ Y}
variable {Q P : LocalObs Y q →ₗ[ℂ] LocalObs Y q}

/-- The two clauses of finite support. No annihilation or commutation clause. -/
def BoxSupported (f : X ⊆ Y) (T : LocalObs Y q →ₗ[ℂ] LocalObs Y q) : Prop :=
  (∀ A, ∃ A', T (regionEmbed f q A) = regionEmbed f q A') ∧
  ∀ (A : LocalObs X q) (B : LocalObs (Y \ X) q),
    T (regionEmbed f q A * regionEmbed Finset.sdiff_subset q B) =
      T (regionEmbed f q A) * regionEmbed Finset.sdiff_subset q B

theorem supported_kill (hQ : BoxSupported h Q) (h1 : Q 1 = 0) (B : LocalObs (Y \ X) q) :
    Q (regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q B) = 0 := by
  simpa only [map_one, Matrix.one_mul, h1, Matrix.zero_mul] using hQ.2 1 B

/-- Both right factors lie in the complement, even when they overlap each other. -/
theorem supported_triple_left (hQ : BoxSupported h Q) (g : Z ⊆ Y) (k : W ⊆ Y)
    (hd : Disjoint X Z) (he : Disjoint X W)
    (A : LocalObs X q) (B : LocalObs Z q) (C : LocalObs W q) :
    Q (regionEmbed h q A * regionEmbed g q B * regionEmbed k q C) =
      Q (regionEmbed h q A) * regionEmbed g q B * regionEmbed k q C := by
  have gz : Z ⊆ Y \ X := fun _ hz =>
    Finset.mem_sdiff.mpr ⟨g hz, fun hx => Finset.disjoint_left.mp hd hx hz⟩
  have kw : W ⊆ Y \ X := fun _ hw =>
    Finset.mem_sdiff.mpr ⟨k hw, fun hx => Finset.disjoint_left.mp he hx hw⟩
  simpa only [map_mul, regionEmbed_trans, Matrix.mul_assoc] using
    hQ.2 A (regionEmbed gz q B * regionEmbed kw q C)

theorem supported_triple_middle (hP : BoxSupported g P) (h : X ⊆ Y) (k : W ⊆ Y)
    (hd : Disjoint X Z) (he : Disjoint Z W)
    (A : LocalObs X q) (B : LocalObs Z q) (C : LocalObs W q) :
    P (regionEmbed h q A * regionEmbed g q B * regionEmbed k q C) =
      regionEmbed h q A * P (regionEmbed g q B) * regionEmbed k q C := by
  obtain ⟨D, hD⟩ := hP.1 B
  rw [(regionEmbed_commute h g hd A B).eq, supported_triple_left hP h k hd.symm he,
    hD, (regionEmbed_commute h g hd A D).eq]

theorem supported_compositions (hQ : BoxSupported h Q) (hP : BoxSupported g P)
    (k : W ⊆ Y) (hd : Disjoint X Z) (he : Disjoint (X ∪ Z) W)
    (A : LocalObs X q) (B : LocalObs Z q) (C : LocalObs W q) :
    let a := regionEmbed h q A
    let b := regionEmbed g q B
    let c := regionEmbed k q C
    Q (P (a * b * c)) = Q a * P b * c ∧ P (Q (a * b * c)) = Q a * P b * c := by
  obtain ⟨hx, hz⟩ := Finset.disjoint_union_left.mp he
  obtain ⟨D, hD⟩ := hP.1 B
  obtain ⟨E, hE⟩ := hQ.1 A
  dsimp only
  constructor
  · rw [supported_triple_middle hP h k hd hz, hD, supported_triple_left hQ g k hd hx]
  · rw [supported_triple_left hQ g k hd hx, hE, supported_triple_middle hP h k hd hz]

end StationaryStates.Common
