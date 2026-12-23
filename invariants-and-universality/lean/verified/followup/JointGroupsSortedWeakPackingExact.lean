module
public import JointGroupsSortedSeedProgramExact
public import UniformArrayWeakExact

@[expose] public section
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

#print axioms packedWeakGuestArray_at
end
end IU.Root.Ch17.JointGroups
