module
public import JointGroupsSortedTensorScopeExact
public import JointGroupsSortedInterpolationCoreExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section TensorSet
variable {r : ℕ} (hr : 0 < r) {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a)
variable (A : SortedSetCode (multiTensorSignature r hr) a)

def tensorSet_weakAsk : Array r a (Slot a) :=
  fun v => if h : ∀ k : Fin r, v k ∈ A.carrier (.inl ⟨k⟩) then
    (A.operate PUnit.unit (fun i => ⟨v i,h i⟩)).val else zeroSlot ha

theorem tensorSet_weakAsk_at (x : ∀ k : Fin r, A.carrier (.inl ⟨k⟩)) :
    tensorSet_weakAsk hr ha A (fun k => (x k).val) = (A.operate PUnit.unit x).val := by
  unfold tensorSet_weakAsk
  exact dite_eq_left (fun k => (x k).property)

variable (hb : ℵ₀ ≤ b) (F : Array r b (Slot b))

def tensorSet_weakRaw (v : Fin r → Slot b × Slot b) : Slot b × Slot b :=
  (F (fun i => (v i).1),zeroSlot hb)

def tensorSet_weakRead : SortedSetCode (multiTensorSignature r hr) b :=
  normalizedSortedSet (fun _ => Slot b × Slot b) (fun _ => ⟨zeroSlot hb,zeroSlot hb⟩)
    (fun _ => slot_card_pair hb (Cardinal.mk_ord_toType b).le (Cardinal.mk_ord_toType b).le)
    (fun _ => tensorSet_weakRaw hb F)

theorem tensorSet_weakRead_receives (hab : a ≤ b) (h : WeakArrayReceives (tensorSet_weakAsk hr ha A) F) :
    SortedSetReceives A (tensorSet_weakRead hr hb F) := by
  obtain ⟨l,o,h⟩ := h
  let tag := toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab)
  let e : ∀ s : (multiTensorSignature r hr).sorts, A.carrier s ↪ Slot b × Slot b
    | .inl ⟨i⟩ => ⟨fun x => (l i x.val,tag x.val),fun _ _ h => Subtype.ext (tag.injective (congrArg Prod.snd h))⟩
    | .inr .unit => ⟨fun x => (o x.val,zeroSlot hb),fun _ _ h => Subtype.ext (o.injective (congrArg Prod.fst h))⟩
  apply into_normalizedSortedSet A _ _ _ (fun _ => tensorSet_weakRaw hb F) e
  intro f x
  cases f
  change (F (fun i => l i (x i).val),zeroSlot hb) = (o (A.operate PUnit.unit x).val,zeroSlot hb)
  refine Prod.ext ?_ rfl
  exact (h (fun k => (x k).val)).trans (congrArg o (tensorSet_weakAsk_at hr ha A x))
end TensorSet

def JointMultiTensorCover {I : Type u} (J : ExceptionIdeal I) (r : I → ℕ) (a b : I → Cardinal.{u})
    (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i => MultiTensorReceives (r:=r i) (a:=a i) (b:=b i)) q
def JointWeakArrayCover {I : Type u} (J : ExceptionIdeal I) (r : I → ℕ) (a b : I → Cardinal.{u})
    (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i => WeakArrayReceives (r:=r i) (a:=a i) (b:=b i)) q

theorem tensor_joint_cover_iff_sorted_ordinary {I : Type u} (J : ExceptionIdeal I) (r : I → ℕ)
    (hr : ∀ i, 0 < r i) (a b : I → Cardinal.{u}) (q : Cardinal.{u}) :
    JointMultiTensorCover J r a b q ↔ JointSortedOrdinaryCover J (fun i => multiTensorSignature (r i) (hr i)) a b q :=
  ⟨joint_cover_of_coding J (fun _ => SortedAddCode.toMultiTensor) (fun i => MultiTensorCode.sorted (hr i))
    (fun i => multiTensor_to_sorted_receives (hr i)) q,
    joint_cover_of_coding J (fun i => MultiTensorCode.sorted (hr i)) (fun _ => SortedAddCode.toMultiTensor)
    (fun i => multiTensor_from_sorted_receives (hr i)) q⟩

theorem tensor_joint_cover_iff_weak {I : Type u} (J : ExceptionIdeal I) (r : I → ℕ)
    (hr : ∀ i, 0 < r i) {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hab : ∀ i, a i ≤ b i)
    (q : Cardinal.{u}) :
    JointWeakArrayCover J r a b q ↔ JointSortedSetCover J (fun i => multiTensorSignature (r i) (hr i)) a b q :=
  ⟨joint_cover_of_coding J (fun i => tensorSet_weakAsk (hr i) (ha i)) (fun i => tensorSet_weakRead (hr i) ((ha i).trans (hab i)))
    (fun i A F => tensorSet_weakRead_receives (hr i) (ha i) A ((ha i).trans (hab i)) F (hab i)) q,
    joint_cover_of_coding J (fun i T => multiWeakSortedGuest (ha i) (P:=multiTensorSignature (r i) (hr i)) PUnit.unit T)
    (fun i H => multiWeakArrayHost (P:=multiTensorSignature (r i) (hr i)) PUnit.unit H)
    (fun i T H => multiWeakArrayHost_recovers (P:=multiTensorSignature (r i) (hr i)) (ha i) PUnit.unit T H) q⟩

#print axioms tensor_joint_cover_iff_sorted_ordinary
#print axioms tensor_joint_cover_iff_weak
end
end IU.Root.Ch17.JointGroups
