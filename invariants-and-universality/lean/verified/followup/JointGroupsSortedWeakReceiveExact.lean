module
public import JointGroupsSortedWeakPackingExact

@[expose] public section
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

#print axioms sorted_cover_of_packed_weak
end
end IU.Root.Ch17.JointGroups
