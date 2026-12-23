module
public import JointGroupsCoefficientStreamExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev Digit := ℕ × Bool
abbrev TableWordTag := ULift.{u} (ℕ × Digit)

instance tableWordTag_Countable : Countable (TableWordTag.{u}) :=
  Countable.of_equiv (ℕ × Digit) Equiv.ulift.symm

instance divisibleLetter_Countable : Countable (DivisibleLetter.{u}) :=
  let _ := rationalDivisibleAtom_countable
  Countable.of_equiv RationalDivisibleAtom Equiv.ulift.symm

def coefficientAlphabetSlot {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) :
    (Slot a ⊕ DivisibleLetter.{u}) ↪ Slot a :=
  toOrdinalSlots (by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
    have hD : Cardinal.mk DivisibleLetter.{u} ≤ a := Cardinal.mk_le_aleph0.trans ha
    exact (add_le_add_right hD a).trans_eq (Cardinal.add_eq_self ha))

def coefficientTaggedSlot {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) :
    (Slot a × TableWordTag.{u}) ↪ Slot a :=
  toOrdinalSlots (slot_card_pair ha (Cardinal.mk_ord_toType a).le (Cardinal.mk_le_aleph0.trans ha))

abbrev CoeffProfile (b : Cardinal.{u}) :=
  (ULift.{u} Digit → Slot b) × (DivisibleLetter.{u} → Slot b)

theorem countable_function_slot_bound {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b)
    (I : Type u) [Countable I] : Cardinal.mk (I → Slot b) ≤ b := by
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hb).ne' Cardinal.mk_le_aleph0).trans_eq hpow

def coefficientProfileSlot {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b) :
    CoeffProfile b ↪ Slot b :=
  letI : Countable (ULift.{u} Digit) := Countable.of_equiv Digit Equiv.ulift.symm
  toOrdinalSlots (slot_card_pair hb
    (countable_function_slot_bound hb hpow _) (countable_function_slot_bound hb hpow _))

def coefficientPaintRequest {r : ℕ} {a : Cardinal.{u}} (head : Fin r) (ha : ℵ₀ ≤ a)
    (T : ℕ → Array r a (SmallDivisible a)) : Array r a (Slot a) :=
  letI : Nonempty (Slot a × TableWordTag.{u}) := ⟨(zeroSlot ha,⟨(0,0,false)⟩)⟩
  let d := Function.invFun (coefficientTaggedSlot ha)
  fun x => coefficientAlphabetSlot ha
    (coefficientStream (T (d (x head)).2.down.1 (fun i => (d (x i)).1)) (d (x head)).2.down.2)

theorem coefficientPaintRequest_on {r : ℕ} {a : Cardinal.{u}} (head : Fin r) (ha : ℵ₀ ≤ a)
    (T : ℕ → Array r a (SmallDivisible a)) (n : ℕ) (x : Fin r → Slot a) (k : Digit) :
    coefficientPaintRequest head ha T (fun i => coefficientTaggedSlot ha (x i,⟨(n,k)⟩)) =
      coefficientAlphabetSlot ha (coefficientStream (T n x) k) := by
  let : Nonempty (Slot a × TableWordTag.{u}) := ⟨(zeroSlot ha,⟨(0,0,false)⟩)⟩
  let d := Function.invFun (coefficientTaggedSlot ha)
  have hd (i : Fin r) : d (coefficientTaggedSlot ha (x i,⟨(n,k)⟩)) = (x i,⟨(n,k)⟩) :=
    Function.leftInverse_invFun (coefficientTaggedSlot ha).injective _
  change coefficientAlphabetSlot ha (coefficientStream
    (T (d (coefficientTaggedSlot ha (x head,⟨(n,k)⟩))).2.down.1
      (fun i => (d (coefficientTaggedSlot ha (x i,⟨(n,k)⟩))).1))
    (d (coefficientTaggedSlot ha (x head,⟨(n,k)⟩))).2.down.2) = _
  simp only [hd]

def coefficientReadHost {r : ℕ} {b : Cardinal.{u}} (head : Fin r) (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b)
    (H : Array r b (Slot b)) : Array r b (SmallDivisible b) :=
  letI : Nonempty (CoeffProfile b) := ⟨(fun _ => zeroSlot hb,fun _ => zeroSlot hb)⟩
  let d := Function.invFun (coefficientProfileSlot hb hpow)
  fun x => decodeCoefficientStream (d (x head)).2 (fun k => H (fun i => (d (x i)).1 ⟨k⟩))

theorem coefficientReadHost_on {r : ℕ} {b : Cardinal.{u}} (head : Fin r) (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b)
    (H : Array r b (Slot b)) (f : Fin r → CoeffProfile b) :
    coefficientReadHost head hb hpow H (fun i => coefficientProfileSlot hb hpow (f i)) =
      decodeCoefficientStream (f head).2 (fun k => H (fun i => (f i).1 ⟨k⟩)) := by
  let : Nonempty (CoeffProfile b) := ⟨(fun _ => zeroSlot hb,fun _ => zeroSlot hb)⟩
  let d := Function.invFun (coefficientProfileSlot hb hpow)
  have hd (i : Fin r) : d (coefficientProfileSlot hb hpow (f i)) = f i :=
    Function.leftInverse_invFun (coefficientProfileSlot hb hpow).injective _
  change decodeCoefficientStream (d (coefficientProfileSlot hb hpow (f head))).2
    (fun k => H (fun i => (d (coefficientProfileSlot hb hpow (f i))).1 ⟨k⟩)) = _
  simp only [hd]

theorem coefficient_one_array_recovers {r : ℕ} {a b : Cardinal.{u}} (head : Fin r)
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b) (T : ℕ → Array r a (SmallDivisible a))
    (H : Array r b (Slot b)) (h : WeakArrayReceives (coefficientPaintRequest head ha T) H) :
    ∃ (e : Slot a ↪ Slot b) (f : ℕ → Fin r → Slot a → Slot b),
      ∀ n x, coefficientReadHost head (ha.trans hab) hpow H (fun i => f n i (x i)) =
        Finsupp.embDomain e (T n x) := by
  obtain ⟨l,e,hl⟩ := h
  let E := (coefficientAlphabetSlot ha).trans e
  let eBasis : Slot a ↪ Slot b := (⟨Sum.inl,Sum.inl_injective⟩ : Slot a ↪ Slot a ⊕ DivisibleLetter.{u}).trans E
  let F (n : ℕ) (i : Fin r) (x : Slot a) : CoeffProfile b :=
    (fun k => l i (coefficientTaggedSlot ha (x,⟨(n,k.down)⟩)),fun c => E (Sum.inr c))
  refine ⟨eBasis,fun n i x => coefficientProfileSlot (ha.trans hab) hpow (F n i x),fun n x => ?_⟩
  rw [coefficientReadHost_on]
  apply decode_coefficientStream_correct (T n x) E
  intro k
  have hA := hl (fun i => coefficientTaggedSlot ha (x i,⟨(n,k)⟩))
  rw [coefficientPaintRequest_on] at hA
  exact hA

/-- Reading coefficients (15.3.5, uni:read). Apply a given weak
receiving family unchanged in its index set. An entire countable list
gets the same basis-index injection, with labels chosen per member. -/
theorem reading_coefficients_exact {r : ℕ} (hr : 2 ≤ r) {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (S : Set (Array r b (Slot b)))
    (hS : ∀ A : Array r a (Slot a), ∃ H ∈ S, WeakArrayReceives A H) :
    ∃ decode : S → Array r b (SmallDivisible b),
      ∀ T : ℕ → Array r a (SmallDivisible a),
      ∃ (H : S) (e : Slot a ↪ Slot b) (f : ℕ → Fin r → Slot a → Slot b),
        ∀ n x, decode H (fun i => f n i (x i)) = Finsupp.embDomain e (T n x) := by
  let head : Fin r := ⟨0,by omega⟩
  refine ⟨fun H => coefficientReadHost head (ha.trans hab) hpow H.val,fun T => ?_⟩
  obtain ⟨H,hH,h⟩ := hS (coefficientPaintRequest head ha T)
  obtain ⟨e,f,hf⟩ := coefficient_one_array_recovers head ha hab hpow T H h
  exact ⟨⟨H,hH⟩,e,f,hf⟩

#print axioms coefficient_one_array_recovers
#print axioms reading_coefficients_exact
end
end IU.Root.Ch17.JointGroups
