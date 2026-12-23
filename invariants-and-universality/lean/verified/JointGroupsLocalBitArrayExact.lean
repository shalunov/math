module
public import UniformArrayArityExact
public import JointGroupsPrimeTableExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Packing
open IU.Root IU.Root.Ch17.JointGroups
noncomputable section

def LocalBitCover (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (TableReceives (X:=Bitslot.{u}) (a:=a) (b:=b)) q

def tableFromFullArray {a : Cardinal.{u}} (F : Array 2 a Bitslot.{u}) : BitTable a :=
  ⟨Set.univ,Set.univ,fun x y => F (twoRecord x.val y.val)⟩

def padBitTable {a : Cardinal.{u}} (T : BitTable a) : Array 2 a Bitslot.{u} :=
  fun x => if hr : x 0 ∈ T.rows then if hc : x 1 ∈ T.cols then T.val ⟨x 0,hr⟩ ⟨x 1,hc⟩ else ⟨false⟩ else ⟨false⟩

theorem padBitTable_pair {a : Cardinal.{u}} (T : BitTable a) (x : T.rows) (y : T.cols) :
    padBitTable T (twoRecord x.val y.val) = T.val x y := by
  unfold padBitTable
  simp [x.property,y.property]

theorem tableCover_to_array_cover {a b q : Cardinal.{u}} :
    LocalBitCover a b q → ArrayCover 2 a b Bitslot.{u} q := by
  refine cofinalAt_of_coding tableFromFullArray padBitTable ?_ q
  rintro A H ⟨f,g,h⟩
  let left (x : Slot a) : Slot b := (f ⟨x,Set.mem_univ _⟩).val
  let right (x : Slot a) : Slot b := (g ⟨x,Set.mem_univ _⟩).val
  refine ⟨twoRecord left right,fun x => ?_⟩
  have he : (fun i => (twoRecord left right) i (x i)) =
      twoRecord (left (x 0)) (right (x 1)) := by
    funext i
    fin_cases i <;> rfl
  rw [he,padBitTable_pair]
  exact (h ⟨x 0,Set.mem_univ _⟩ ⟨x 1,Set.mem_univ _⟩).trans (congrArg A (twoRecord_eta x))

theorem arrayCover_to_table_cover {a b q : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    ArrayCover 2 a b Bitslot.{u} q → LocalBitCover a b q := by
  let hb := ha.trans hab
  let E : Slot b × Slot a ↪ Slot b :=
    toOrdinalSlots (slot_card_pair hb (Cardinal.mk_ord_toType _).le ((Cardinal.mk_ord_toType _).trans_le hab))
  let : Nonempty (Slot b × Slot a) := ⟨zeroSlot hb,zeroSlot ha⟩
  let de := Function.invFun E
  have hd (z : Slot b × Slot a) : de (E z) = z := Function.leftInverse_invFun E.injective z
  let read (H : Array 2 b Bitslot.{u}) : BitTable b :=
    ⟨Set.univ,Set.univ,fun x y => H (twoRecord (de x.val).1 (de y.val).1)⟩
  refine cofinalAt_of_coding padBitTable read ?_ q
  rintro A H ⟨l,hl⟩
  let F : A.rows ↪ (read H).rows :=
    ⟨fun x => ⟨E (l 0 x.val,x.val),Set.mem_univ _⟩,
      fun _ _ h => Subtype.ext (congrArg Prod.snd (E.injective (congrArg Subtype.val h)))⟩
  let G : A.cols ↪ (read H).cols :=
    ⟨fun x => ⟨E (l 1 x.val,x.val),Set.mem_univ _⟩,
      fun _ _ h => Subtype.ext (congrArg Prod.snd (E.injective (congrArg Subtype.val h)))⟩
  refine ⟨F,G,fun x y => ?_⟩
  change H (twoRecord (de (E (l 0 x.val,x.val))).1 (de (E (l 1 y.val,y.val))).1) = _
  simp only [hd]
  have he : twoRecord (l 0 x.val) (l 1 y.val) = fun i => l i (twoRecord x.val y.val i) := by
    funext i
    fin_cases i <;> rfl
  rw [he,hl,padBitTable_pair]

theorem localBitCover_iff_arrayCover {a b q : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    LocalBitCover a b q ↔ ArrayCover 2 a b Bitslot.{u} q :=
  ⟨tableCover_to_array_cover,arrayCover_to_table_cover ha hab⟩

#print axioms localBitCover_iff_arrayCover
end
end IU.Root.Packing
