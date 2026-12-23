module
public import UniformArrayArityExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Packing
open IU.Root IU.Root.Ch17.JointGroups
noncomputable section

def WeakArrayReceives {r : ℕ} {a b : Cardinal.{u}}
    (A : Array r a (Slot a)) (H : Array r b (Slot b)) : Prop :=
  ∃ (f : Fin r → Slot a → Slot b) (e : Slot a ↪ Slot b), ∀ x, H (fun i => f i (x i)) = e (A x)

def WeakArrayCover (r : ℕ) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (WeakArrayReceives (r:=r) (a:=a) (b:=b)) q

def WeakArrayNumber (r : ℕ) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | WeakArrayCover r a b q}

theorem fixed_array_to_weak {r : ℕ} {a b q : Cardinal.{u}} (hab : a ≤ b) :
    ArrayCover r a b (Slot a) q → WeakArrayCover r a b q := by
  let e : Slot a ↪ Slot b := toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab)
  refine cofinalAt_of_coding id (fun H => e ∘ H) ?_ q
  rintro A H ⟨f,hf⟩
  exact ⟨f,e,fun x => congrArg e (hf x)⟩

theorem weak_array_to_bits {r : ℕ} (k : Fin r) {a b q : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) :
    WeakArrayCover r a b q → ArrayCover r a b Bitslot.{u} q := by
  have hbit : Cardinal.mk (Bitslot.{u}) ≤ a := by simpa using (Cardinal.natCast_le_aleph0 (n:=2)).trans ha
  let e : Bitslot.{u} ↪ Slot a := toOrdinalSlots hbit
  let E : Slot b × Slot b ↪ Slot b :=
    toOrdinalSlots (slot_card_pair hb (Cardinal.mk_ord_toType b).le (Cardinal.mk_ord_toType b).le)
  let : Nonempty (Slot b × Slot b) := ⟨zeroSlot hb,zeroSlot hb⟩
  let de := Function.invFun E
  have he (x : Slot b × Slot b) : de (E x) = x := Function.leftInverse_invFun E.injective x
  let ask (A : Array r a Bitslot.{u}) : Array r a (Slot a) := e ∘ A
  let get (H : Array r b (Slot b)) : Array r b Bitslot.{u} :=
    fun x => ⟨decide (H (fun i => (de (x i)).1) = (de (x k)).2)⟩
  refine cofinalAt_of_coding ask get ?_ q
  rintro A H ⟨l,cols,h⟩
  let t := cols (e ⟨true⟩)
  refine ⟨fun i x => E (l i x,t),fun x => ?_⟩
  apply ULift.ext
  change decide (H (fun i => (de (E (l i (x i),t))).1) = (de (E (l k (x k),t))).2) = (A x).down
  simp only [he]
  have hh : H (fun i => l i (x i)) = cols (e (A x)) := h x
  have htest : H (fun i => l i (x i)) = t ↔ (A x).down = true := by
    rw [hh]
    constructor
    · intro h₀
      exact congrArg ULift.down (e.injective (cols.injective h₀))
    · intro h₀
      exact congrArg (fun z => cols (e z)) (ULift.ext h₀)
  cases hh' : (A x).down <;> simp [htest,hh']

theorem collapse_numbers_of_binary {r : ℕ} (hr : 2 ≤ r) {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hab : a ≤ b) (h : ArrayNumber 2 a b (Slot b) = ArrayNumber 2 a b Bitslot.{u}) :
    ArrayNumber r a b Bitslot.{u} = ArrayNumber 2 a b Bitslot.{u} ∧
      WeakArrayNumber r a b = ArrayNumber 2 a b Bitslot.{u} ∧
      ArrayNumber r a b (Slot a) = ArrayNumber 2 a b Bitslot.{u} ∧
      ArrayNumber r a b (Slot b) = ArrayNumber 2 a b Bitslot.{u} := by
  let k : Fin r := ⟨0,by omega⟩
  let : Nonempty (Slot a) := slot_nonempty ha
  let : Nonempty (Slot b) := slot_nonempty (ha.trans hab)
  let e : Slot a ↪ Slot b := toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab)
  have high (q : Cardinal.{u}) :
      ArrayCover r a b (Slot b) q ↔ ArrayCover 2 a b Bitslot.{u} q :=
    (arity_reduce_largest hr ha (ha.trans hab) q).trans
      ((arrayCover_iff_number ha hab q).trans (h ▸ (arrayCover_iff_number ha hab q).symm))
  have lo (q : Cardinal.{u}) : ArrayCover r a b Bitslot.{u} q ↔ ArrayCover 2 a b Bitslot.{u} q :=
    ⟨repeat_to_binary hr (ha.trans hab) q,fun hh => weak_array_to_bits k ha (ha.trans hab)
      (fixed_array_to_weak hab (array_palette_embedding e q ((high q).mpr hh)))⟩
  have mid (q : Cardinal.{u}) : WeakArrayCover r a b q ↔ ArrayCover 2 a b Bitslot.{u} q :=
    ⟨fun hh => (lo q).mp (weak_array_to_bits k ha (ha.trans hab) hh),
      fun hh => fixed_array_to_weak hab (array_palette_embedding e q ((high q).mpr hh))⟩
  have fixed (q : Cardinal.{u}) : ArrayCover r a b (Slot a) q ↔ ArrayCover 2 a b Bitslot.{u} q :=
    ⟨fun hh => (mid q).mp (fixed_array_to_weak hab hh),fun hh => array_palette_embedding e q ((high q).mpr hh)⟩
  exact ⟨arrayNumber_eq_of_all_budgets lo,congrArg sInf (Set.ext fun q => mid q),
    arrayNumber_eq_of_all_budgets fixed,arrayNumber_eq_of_all_budgets high⟩

#print axioms collapse_numbers_of_binary
end
end IU.Root.Packing
