import SharpLiteralTagBounds
import SharpOldPaddedRanks
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

theorem sharp_ground_union (M : Presentation O) (g : Generic O G) (a : V.obj) :
    check M g (V.sUnion a) = (extension M g).sUnion (check M g a) := by
  let E := extension M g
  let k := check M g
  apply E.laws.ext
  intro x
  constructor
  · intro h
    obtain ⟨x₀,m,rfl⟩ := ((extension_spec M g).1 _ _).mp h
    obtain ⟨y,hy,mx⟩ := (V.laws.union_spec _ _).mp m
    exact (E.laws.union_spec _ _).mpr ⟨k y,
      (sharp_ground_membership M g _ _).mpr hy,(sharp_ground_membership M g _ _).mpr mx⟩
  · intro h
    obtain ⟨y,hy,mx⟩ := (E.laws.union_spec _ _).mp h
    obtain ⟨y₀,hy₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hy
    obtain ⟨x₀,hx₀,rfl⟩ := ((extension_spec M g).1 _ _).mp mx
    exact (sharp_ground_membership M g _ _).mpr
      ((V.laws.union_spec _ _).mpr ⟨y₀,hy₀,hx₀⟩)

theorem sharp_ground_tag (M : Presentation O) (g : Generic O G) (n : Nat) :
    check M g (sharpTag V n) = sharpTag (extension M g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sharpTag,Sets.succ,Sets.singleton,sharp_ground_union M g,sharp_ground_pair M g,ih]
    rfl

theorem sharp_ground_children_tags (M : Presentation O) (g : Generic O G) :
    check M g (sharpChildrenTags V) = sharpChildrenTags (extension M g) := by
  simp only [sharpChildrenTags,Sets.singleton,sharp_ground_union M g,
    sharp_ground_pair M g,sharp_ground_tag M g]
  rfl

theorem sharp_ground_literal_masks (M : Presentation O) (g : Generic O G) :
    check M g (sharpLiteralMasks V) = sharpLiteralMasks (extension M g) := by
  simp only [sharpLiteralMasks,Sets.singleton,sharp_ground_union M g,
    sharp_ground_pair M g,sharp_ground_tag M g]
  rfl

end IU13B2.Dyadic.InternalTree.Loom
