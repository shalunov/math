import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Fin.Tuple.Basic

section
universe u
open scoped Cardinal

namespace IU.Root

/-- A cardinal-bounded cover for a relation; no assumption of endomorphism or preorder. -/
def CofinalAt {X Y : Type u} (R : X → Y → Prop) (c : Cardinal.{u}) : Prop :=
  ∃ S : Set Y, Cardinal.mk S ≤ c ∧ ∀ x, ∃ y ∈ S, R x y

/-- Decode an entire covering family, without increasing its cardinal. -/
theorem cofinalAt_of_coding {X Y A B : Type u} {R : X → Y → Prop} {S : A → B → Prop}
    (code : X → A) (read : B → Y)
    (h : ∀ x b, S (code x) b → R x (read b)) (c : Cardinal.{u})
    (hc : CofinalAt S c) : CofinalAt R c := by
  obtain ⟨T,hT, Tall⟩ := hc
  refine ⟨read '' T, ?_, ?_⟩
  · exact Cardinal.mk_image_le.trans hT
  · intro x
    obtain ⟨b, hb, hcb⟩ := Tall (code x)
    exact ⟨read b, ⟨b,hb,rfl⟩, h x b hcb⟩

/-- `Order.cof` is the book's product cardinal when the covering relation is a preorder. -/
theorem orderCof_le_iff_cofinalAt {X : Type u} [Preorder X] (c : Cardinal.{u}) :
    Order.cof X ≤ c ↔ CofinalAt (fun (a b : X) => a ≤ b) c := by
  constructor
  · intro h
    obtain ⟨T, hT, hcard⟩ := Order.exists_cof_eq X
    exact ⟨T, hcard.le.trans h, hT⟩
  · rintro ⟨T,hT,hCof⟩
    exact (Order.cof_le hCof).trans hT


end IU.Root
end

section
/-! Literal declaration split of JointGroupsSortedSignatureExact; declare set-sort data and
the set-cover predicate before the additive/pure layer. No cover or purity theorem is
assumed here. Established qualified names are intentionally retained in this isolated DAG. -/

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure SortedOperationSignature where
  sorts : Type u
  Sym : Type u
  arity : Sym → ℕ
  positive : ∀ a, 0 < arity a
  input : (a : Sym) → Fin (arity a) → sorts
  output : Sym → sorts

structure SortedSetCode (S : SortedOperationSignature.{u}) (a : Cardinal.{u}) where
  carrier : S.sorts → Set a.ord.ToType
  nonempty : ∀ s, (carrier s).Nonempty
  operate : ∀ f : S.Sym, (∀ i, carrier (S.input f i)) → carrier (S.output f)

def SortedSetReceives {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedSetCode S a) (H : SortedSetCode S b) : Prop :=
  ∃ e : ∀ s, A.carrier s ↪ H.carrier s, ∀ f x,
    H.operate f (fun i => e (S.input f i) (x i)) = e (S.output f) (A.operate f x)

def SortedSetCover (S : SortedOperationSignature.{u}) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (SortedSetReceives (S:=S) (a:=a) (b:=b)) q

end
end IU.Root.Ch17.JointGroups
end

section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev SortedGuestName {S : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedSetCode S a) :=
  Σ s : S.sorts, A.carrier s

end
end IU.Root.Ch17.JointGroups
end

section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def toOrdinalSlots {X : Type u} {a : Cardinal.{u}} (h : Cardinal.mk X ≤ a) : X ↪ a.ord.ToType :=
  Classical.choice ((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_ord_toType a).symm))

end
end IU.Root.Ch17.JointGroups
end

section
open scoped Cardinal Classical
universe u
namespace IU.Root.Packing
open IU.Root IU.Root.Ch17.JointGroups
noncomputable section

abbrev Slot (b : Cardinal.{u}) := b.ord.ToType
abbrev Bitslot := ULift.{u} Bool
abbrev Array (r : ℕ) (b : Cardinal.{u}) (X : Type u) := (Fin r → Slot b) → X

def ArrayReceives {r : ℕ} {a b : Cardinal.{u}} {X : Type u} (A : Array r a X) (H : Array r b X) : Prop :=
  ∃ l : Fin r → Slot a → Slot b, ∀ x, H (fun i => l i (x i)) = A x

def ArrayCover (r : ℕ) (a b : Cardinal.{u}) (X : Type u) (q : Cardinal.{u}) : Prop :=
  CofinalAt (ArrayReceives (r:=r) (a:=a) (b:=b) (X:=X)) q

def ArrayNumber (r : ℕ) (a b : Cardinal.{u}) (X : Type u) : Cardinal.{u} :=
  sInf {q | ArrayCover r a b X q}

def zeroSlot {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) : Slot b :=
  Ordinal.ToType.mk ⟨0,show (0 : Ordinal.{u}) < b.ord from Cardinal.lt_ord.mpr (by
    rw [Ordinal.card_zero]
    exact Cardinal.aleph0_pos.trans_le hb)⟩

theorem array_cover_mono {r : ℕ} {a b q q' : Cardinal.{u}} {X : Type u} (h : q ≤ q') :
    ArrayCover r a b X q → ArrayCover r a b X q' := by
  rintro ⟨S,hS,hCov⟩
  exact ⟨S,hS.trans h,hCov⟩

theorem slot_nonempty {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) : Nonempty (Slot b) :=
  ⟨zeroSlot hb⟩

theorem slot_card_pair {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) {X Y : Type u}
    (hx : Cardinal.mk X ≤ b) (hy : Cardinal.mk Y ≤ b) : Cardinal.mk (X × Y) ≤ b := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' hx hy).trans_eq (Cardinal.mul_eq_self hb)

theorem slot_card_power {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (r : ℕ) :
    Cardinal.mk (Fin r → Slot b) ≤ b := by
  rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_ord_toType,Cardinal.mk_fin,Cardinal.lift_natCast]
  exact Cardinal.power_nat_le hb

theorem array_retract {r : ℕ} {a b : Cardinal.{u}} {X Y : Type u}
    (e : Y → X) (d : X → Y) (h : Function.LeftInverse d e) (q : Cardinal.{u}) :
    ArrayCover r a b X q → ArrayCover r a b Y q := by
  apply cofinalAt_of_coding (fun (A : Array r a Y) => e ∘ A) (fun (H : Array r b X) => d ∘ H) ?_ q
  rintro A H ⟨l,hl⟩
  exact ⟨l,fun x => (congrArg d (hl x)).trans (h (A x))⟩

theorem array_palette_embedding {r : ℕ} {a b : Cardinal.{u}} {X Y : Type u}
    [Nonempty X] (e : X ↪ Y) (q : Cardinal.{u}) :
    ArrayCover r a b Y q → ArrayCover r a b X q :=
  array_retract e (Function.invFun e) (Function.leftInverse_invFun e.injective) q

theorem array_bit_lower {r : ℕ} {a b : Cardinal.{u}} {X : Type u} (hX : (2 : Cardinal.{u}) ≤ Cardinal.mk X)
    (q : Cardinal.{u}) : ArrayCover r a b X q → ArrayCover r a b Bitslot.{u} q := by
  have hB : Cardinal.mk (Bitslot.{u}) ≤ Cardinal.mk X := by simpa using hX
  exact array_palette_embedding (Classical.choice ((Cardinal.le_def _ _).mp hB)) q

theorem arrayCover_has_some {r : ℕ} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) {X : Type u} [Nonempty X] :
    {q | ArrayCover r a b X q}.Nonempty := by
  classical
  let : Nonempty (Slot a) := slot_nonempty ha
  let e := toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab)
  let rd := Function.invFun e
  have hl := Function.leftInverse_invFun e.injective
  let F (A : Array r a X) : Array r b X := fun v => A (fun i => rd (v i))
  have hf (A : Array r a X) : ArrayReceives A (F A) :=
    ⟨fun _ => e,fun x => congrArg A (funext fun i => hl (x i))⟩
  exact ⟨Cardinal.mk (Array r b X),Set.univ,Cardinal.mk_univ.le,fun A => ⟨F A,Set.mem_univ _,hf A⟩⟩

theorem arrayCover_iff_number {r : ℕ} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    {X : Type u} [Nonempty X] (q : Cardinal.{u}) :
    ArrayCover r a b X q ↔ ArrayNumber r a b X ≤ q := by
  let S := {q | ArrayCover r a b X q}
  have hi : sInf S ∈ S := csInf_mem (arrayCover_has_some ha hab)
  exact ⟨fun h => csInf_le (OrderBot.bddBelow S) h,fun h => array_cover_mono h hi⟩

theorem arrayNumber_eq_of_all_budgets {r s : ℕ} {a b : Cardinal.{u}} {X Y : Type u}
    (h : ∀ q, ArrayCover r a b X q ↔ ArrayCover s a b Y q) :
    ArrayNumber r a b X = ArrayNumber s a b Y :=
  congrArg sInf (Set.ext fun q => h q)

end
end IU.Root.Packing
end

section
/-! The literal three weak-color definitions from UniformArrayWeakExact,
public Git blob 91b9e23b2f4c9f97dcaf70ba83752d6185279a0f. The original arity
and binary-collapse proof branches are not needed to state or prove §15.8.1.
This isolated module keeps the same names and exact declaration bodies. -/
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

end
end IU.Root.Packing
end

section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Pack
variable {P : SortedOperationSignature.{u}} {r : ℕ} {a : Cardinal.{u}} (A : SortedSetCode P a)
variable (ha : ℵ₀ ≤ a) (hr : 0 < r) (hn : ∀ f, P.arity f ≤ r)

def weakRaisedIndex (f : P.Sym) (i : Fin (P.arity f)) : Fin r := ⟨i.val,i.isLt.trans_le (hn f)⟩

def weakInputCode [Countable P.Sym] : (P.Sym × Slot a) ↪ Slot a :=
  toOrdinalSlots (slot_card_pair ha (Cardinal.mk_le_aleph0.trans ha) (Cardinal.mk_ord_toType a).le)

def weakInputDecode [Countable P.Sym] [Nonempty P.Sym] : Slot a → P.Sym × Slot a :=
  letI : Nonempty (Slot a) := slot_nonempty ha
  Function.invFun (weakInputCode (P:=P) ha)

theorem weakInputDecode_code [Countable P.Sym] [Nonempty P.Sym] (p : P.Sym × Slot a) :
    weakInputDecode ha (weakInputCode ha p) = p := by
  let : Nonempty (Slot a) := slot_nonempty ha
  exact Function.leftInverse_invFun (weakInputCode ha).injective p

include ha in
theorem weakGuestNames_card [Countable P.sorts] : Cardinal.mk (SortedGuestName A) ≤ a := by
  let e (x : SortedGuestName A) :=
    (toOrdinalSlots (Cardinal.mk_le_aleph0.trans ha : Cardinal.mk P.sorts ≤ a) x.1,x.2.val)
  have he : Function.Injective e := by
    rintro ⟨s,x⟩ ⟨t,y⟩ hh
    have hst : s = t := (toOrdinalSlots (Cardinal.mk_le_aleph0.trans ha)).injective (congrArg Prod.fst hh)
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext (congrArg Prod.snd hh))
  exact (Cardinal.mk_le_of_injective he).trans (slot_card_pair ha
    (Cardinal.mk_ord_toType a).le (Cardinal.mk_ord_toType a).le)

def weakOutputCode [Countable P.sorts] : SortedGuestName A ↪ Slot a :=
  toOrdinalSlots (weakGuestNames_card A ha)

def weakPaddedArg [Countable P.Sym] (f : P.Sym) (x : ∀ i, A.carrier (P.input f i)) (k : Fin r) : Slot a :=
  weakInputCode ha (f,if h : k.val < P.arity f then (x ⟨k.val,h⟩).val else zeroSlot ha)

theorem weakPaddedArg_real [Countable P.Sym] (f : P.Sym) (x : ∀ i, A.carrier (P.input f i)) (i : Fin (P.arity f)) :
    weakPaddedArg A ha f x (weakRaisedIndex hn f i) = weakInputCode ha (f,(x i).val) := by
  simp [weakPaddedArg,weakRaisedIndex,i.isLt]

theorem weakPaddedArg_dummy [Countable P.Sym] (f : P.Sym) (x : ∀ i, A.carrier (P.input f i))
    (k : Fin r) (hk : ¬k.val < P.arity f) :
    weakPaddedArg A ha f x k = weakInputCode ha (f,zeroSlot ha) := by
  simp only [weakPaddedArg,dite_eq_right hk]

variable [Countable P.Sym] [Countable P.sorts] [Nonempty P.Sym]

def packedWeakGuestArray : Array r a (Slot a) :=
  fun v =>
    let f := (weakInputDecode (P:=P) ha (v ⟨0,hr⟩)).1
    let x (i : Fin (P.arity f)) := (weakInputDecode (P:=P) ha (v (weakRaisedIndex hn f i))).2
    if h : ∀ i, x i ∈ A.carrier (P.input f i) then
      weakOutputCode A ha ⟨P.output f,A.operate f (fun i => ⟨x i,h i⟩)⟩
    else zeroSlot ha

theorem packedWeakGuestArray_at (f : P.Sym) (x : ∀ i, A.carrier (P.input f i)) :
    packedWeakGuestArray A ha hr hn (weakPaddedArg A ha f x) =
      weakOutputCode A ha ⟨P.output f,A.operate f x⟩ := by
  have hz : weakRaisedIndex hn f ⟨0,P.positive f⟩ = (⟨0,hr⟩ : Fin r) := rfl
  have htag : (weakInputDecode (P:=P) ha (weakPaddedArg A ha f x ⟨0,hr⟩)).1 = f := by
    rw [← hz,weakPaddedArg_real,weakInputDecode_code]
  have hval (i : Fin (P.arity f)) :
      (weakInputDecode (P:=P) ha (weakPaddedArg A ha f x (weakRaisedIndex hn f i))).2 = (x i).val := by
    rw [weakPaddedArg_real,weakInputDecode_code]
  unfold packedWeakGuestArray
  dsimp only
  rw [htag]
  simp only [hval,dite_eq_left (fun i => (x i).property)]
end Pack

end
end IU.Root.Ch17.JointGroups
end

section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def normalizedSetSort {X : Type u} {b : Cardinal.{u}} (h : Cardinal.mk X ≤ b) :
    Set b.ord.ToType :=
  Set.range (toOrdinalSlots h)

def normalizedSortIso {X : Type u} {b : Cardinal.{u}} (h : Cardinal.mk X ≤ b) :
    X ≃ normalizedSetSort h :=
  Equiv.ofInjective _ (toOrdinalSlots h).injective

def normalizedSortedSet {S : SortedOperationSignature.{u}} {b : Cardinal.{u}}
    (X : S.sorts → Type u) (nx : ∀ s, Nonempty (X s))
    (h : ∀ s, Cardinal.mk (X s) ≤ b)
    (op : ∀ f : S.Sym, (∀ i, X (S.input f i)) → X (S.output f)) :
    SortedSetCode S b :=
  ⟨fun s => normalizedSetSort (h s),fun s => by
    obtain ⟨x⟩ := nx s
    exact ⟨toOrdinalSlots (h s) x,⟨x,rfl⟩⟩,
    fun f x => normalizedSortIso (h (S.output f))
      (op f (fun i => (normalizedSortIso (h (S.input f i))).symm (x i)))⟩

theorem normalizedSortedSet_read {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (X : S.sorts → Type u) (nx : ∀ s, Nonempty (X s))
    (h : ∀ s, Cardinal.mk (X s) ≤ a)
    (op : ∀ f : S.Sym, (∀ i, X (S.input f i)) → X (S.output f)) (H : SortedSetCode S b)
    (hr : SortedSetReceives (normalizedSortedSet X nx h op) H) :
    ∃ e : ∀ s, X s ↪ H.carrier s, ∀ f x,
      H.operate f (fun i => e (S.input f i) (x i)) = e (S.output f) (op f x) := by
  obtain ⟨e,he⟩ := hr
  let e' (s : S.sorts) := (normalizedSortIso (h s)).toEmbedding.trans (e s)
  refine ⟨e',fun f x => ?_⟩
  have hx := he f (fun i => normalizedSortIso (h (S.input f i)) (x i))
  change H.operate f (fun i => e' (S.input f i) (x i)) =
    e' (S.output f) (op f (fun i =>
      (normalizedSortIso (h (S.input f i))).symm (normalizedSortIso (h (S.input f i)) (x i)))) at hx
  simpa only [Equiv.symm_apply_apply] using hx

theorem into_normalizedSortedSet {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedSetCode S a) (X : S.sorts → Type u) (nx : ∀ s, Nonempty (X s))
    (h : ∀ s, Cardinal.mk (X s) ≤ b)
    (op : ∀ f : S.Sym, (∀ i, X (S.input f i)) → X (S.output f))
    (e : ∀ s, A.carrier s ↪ X s)
    (he : ∀ f x, op f (fun i => e (S.input f i) (x i)) = e (S.output f) (A.operate f x)) :
    SortedSetReceives A (normalizedSortedSet X nx h op) := by
  refine ⟨fun s => (e s).trans (normalizedSortIso (h s)).toEmbedding,fun f x => ?_⟩
  change normalizedSortIso (h (S.output f)) (op f (fun i =>
      (normalizedSortIso (h (S.input f i))).symm
        (normalizedSortIso (h (S.input f i)) (e (S.input f i) (x i))))) = _
  simp only [Equiv.symm_apply_apply,he]
  rfl

end
end IU.Root.Ch17.JointGroups
end

section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def IsOutputSort (P : SortedOperationSignature.{u}) (s : P.sorts) : Prop :=
  ∃ f, P.output f = s

def NoOutputReused (P : SortedOperationSignature.{u}) : Prop :=
  ∀ (f g : P.Sym) (i : Fin (P.arity g)), P.output f ≠ P.input g i

abbrev PackedInputProfile (P : SortedOperationSignature.{u}) (r : ℕ) (b : Cardinal.{u}) :=
  Slot b × (((Σ f : P.Sym, Fin (P.arity f)) → Slot b) × (P.Sym × Fin r → Slot b))

def constantOutputProfile (P : SortedOperationSignature.{u}) (r : ℕ) {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (z : Slot b) : PackedInputProfile P r b :=
  (z,(fun _ => zeroSlot hb,fun _ => zeroSlot hb))

theorem packedProfile_card {P : SortedOperationSignature.{u}} [Countable P.Sym] (r : ℕ) {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hp : b ^ ℵ₀ = b) : Cardinal.mk (PackedInputProfile P r b) ≤ b := by
  have hA (I : Type u) [Countable I] : Cardinal.mk (I → Slot b) ≤ b := by
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
    exact (Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le hb)) Cardinal.mk_le_aleph0).trans_eq hp
  exact slot_card_pair hb (Cardinal.mk_ord_toType b).le (slot_card_pair hb (hA _) (hA _))

section Read
variable {P : SortedOperationSignature.{u}} {r : ℕ} {a b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
variable (H : Array r b (Slot b)) (f : P.Sym)

def weakHostProfileArg (v : Fin (P.arity f) → PackedInputProfile P r b) (k : Fin r) : Slot b :=
  if hh : k.val < P.arity f then (v ⟨k.val,hh⟩).2.1 ⟨f,⟨k.val,hh⟩⟩
  else (v ⟨0,P.positive f⟩).2.2 (f,k)

def weakHostProfileOp (v : Fin (P.arity f) → PackedInputProfile P r b) : PackedInputProfile P r b :=
  constantOutputProfile P r hb (H (weakHostProfileArg f v))

variable [Countable P.Sym]

def weakHostSorted (hpow : b ^ ℵ₀ = b) : SortedSetCode P b :=
  normalizedSortedSet (fun _ => PackedInputProfile P r b) (fun _ => ⟨constantOutputProfile P r hb (zeroSlot hb)⟩)
    (fun _ => packedProfile_card r hb hpow) (weakHostProfileOp hb H)

variable [Countable P.sorts]
variable (A : SortedSetCode P a) (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hn : ∀ f, P.arity f ≤ r)
variable (L : Fin r → Slot a → Slot b) (E : Slot a ↪ Slot b)

def packedWeakEmbed (s : P.sorts) (x : A.carrier s) : PackedInputProfile P r b :=
  if IsOutputSort P s then constantOutputProfile P r hb (E (weakOutputCode A ha ⟨s,x⟩))
  else (toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab) x.val,
    (fun p => L (weakRaisedIndex hn p.1 p.2) (weakInputCode ha (p.1,x.val)),
     fun p => L p.2 (weakInputCode ha (p.1,zeroSlot ha))))

theorem packedWeakEmbed_inj (s : P.sorts) :
    Function.Injective (packedWeakEmbed hb A ha hab hn L E s) := by
  intro x y h
  by_cases hs : IsOutputSort P s
  · simp only [packedWeakEmbed,ite_eq_left hs] at h
    have hp := congrArg Prod.fst h
    have he := (weakOutputCode A ha).injective (E.injective hp)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  · simp only [packedWeakEmbed,ite_eq_right hs] at h
    exact Subtype.ext ((toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab)).injective (congrArg Prod.fst h))

variable [Nonempty P.Sym]

include hab in
theorem packedWeakHost_recovers (hr : 0 < r) (hpow : b ^ ℵ₀ = b) (hNo : NoOutputReused P)
    (h : WeakArrayReceives (packedWeakGuestArray A ha hr hn) H) :
    SortedSetReceives A (weakHostSorted hb H hpow) := by
  obtain ⟨L,E,hL⟩ := h
  let e (s : P.sorts) : A.carrier s ↪ PackedInputProfile P r b :=
    ⟨packedWeakEmbed hb A ha hab hn L E s,packedWeakEmbed_inj hb A ha hab hn L E s⟩
  apply into_normalizedSortedSet A _ _ _ (weakHostProfileOp hb H) e
  intro g x
  have hIn (i : Fin (P.arity g)) : ¬ IsOutputSort P (P.input g i) := fun ⟨f,hEq⟩ => hNo f g i hEq
  have hArg :
      weakHostProfileArg g (fun i => e (P.input g i) (x i)) =
        fun k => L k (weakPaddedArg A ha g x k) := by
    funext k
    by_cases hk : k.val < P.arity g
    · have hK : weakRaisedIndex hn g ⟨k.val,hk⟩ = k := rfl
      rw [← hK,weakPaddedArg_real,hK]
      change (if h : k.val < P.arity g then
        (packedWeakEmbed hb A ha hab hn L E (P.input g ⟨k.val,h⟩) (x ⟨k.val,h⟩)).2.1 ⟨g,⟨k.val,h⟩⟩
        else _) = _
      simp only [dite_eq_left hk,packedWeakEmbed,ite_eq_right (hIn ⟨k.val,hk⟩),hK]
    · rw [weakPaddedArg_dummy A ha g x k hk]
      change weakHostProfileArg g
          (fun i => packedWeakEmbed hb A ha hab hn L E (P.input g i) (x i)) k = _
      simp only [weakHostProfileArg,dite_eq_right hk,packedWeakEmbed,ite_eq_right (hIn ⟨0,P.positive g⟩)]
  change constantOutputProfile P r hb (H (weakHostProfileArg g (fun i => e (P.input g i) (x i)))) =
    packedWeakEmbed hb A ha hab hn L E (P.output g) (A.operate g x)
  rw [hArg,hL,packedWeakGuestArray_at]
  simp only [packedWeakEmbed,ite_eq_left (show IsOutputSort P (P.output g) from ⟨g,rfl⟩)]
end Read

theorem sorted_cover_of_packed_weak {P : SortedOperationSignature.{u}} [Countable P.sorts] [Countable P.Sym]
    [Nonempty P.Sym] {a b : Cardinal.{u}} {r : ℕ} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hr : 0 < r)
    (hn : ∀ f, P.arity f ≤ r) (hNo : NoOutputReused P) (hpow : b ^ ℵ₀ = b) (q : Cardinal.{u}) :
    WeakArrayCover r a b q → SortedSetCover P a b q :=
  cofinalAt_of_coding (fun A => packedWeakGuestArray A ha hr hn)
    (fun H => weakHostSorted (ha.trans hab) H hpow)
    (fun A H h => packedWeakHost_recovers (ha.trans hab) H A ha hab hn hr hpow hNo h) q

end
end IU.Root.Ch17.JointGroups
end

#print axioms IU.Root.Ch17.JointGroups.normalizedSortedSet_read
#print axioms IU.Root.Ch17.JointGroups.packedWeakHost_recovers
#print axioms IU.Root.Ch17.JointGroups.sorted_cover_of_packed_weak
