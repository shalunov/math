module
public import JointGroupsSortedSetNormalizeExact
public import UniformArrayArityExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section LowerSource
variable {P : SortedOperationSignature.{u}} {a : Cardinal.{u}} (T : Array 2 a Bitslot.{u})
variable (f : P.Sym) (i j : Fin (P.arity f))

abbrev BitGuestLetter (a : Cardinal.{u}) := Slot a ⊕ (Slot a ⊕ Bitslot.{u})

def leftBitLetter (x : Slot a) : BitGuestLetter a := .inl x
def rightBitLetter (y : Slot a) : BitGuestLetter a := .inr (.inl y)
def bitOutputLetter (d : Bitslot.{u}) : BitGuestLetter a := .inr (.inr d)
def bitBottomLetter : BitGuestLetter a := bitOutputLetter ⟨false⟩

def bitTestGuestRawOp (g : P.Sym) (v : Fin (P.arity g) → BitGuestLetter a) : BitGuestLetter a :=
  if h : f = g then
    match v (h ▸ i), v (h ▸ j) with
    | .inl x,.inr (.inl y) => bitOutputLetter (T (twoRecord x y))
    | _,_ => bitBottomLetter
  else bitBottomLetter

theorem bitGuestLetter_card (ha : ℵ₀ ≤ a) : Cardinal.mk (BitGuestLetter a) ≤ a := by
  have hA := Cardinal.mk_ord_toType a
  have hB : Cardinal.mk Bitslot.{u} ≤ a := by
    simpa only [Cardinal.mk_uLift,Cardinal.mk_bool,Cardinal.lift_ofNat] using
      (show (2 : Cardinal.{u}) ≤ a from Cardinal.ofNat_lt_aleph0.le.trans ha)
  simp only [BitGuestLetter,Cardinal.mk_sum,Cardinal.lift_id,hA]
  have h2 := (add_le_add (le_refl a) hB).trans_eq (Cardinal.add_eq_self ha)
  exact (add_le_add (le_refl a) h2).trans_eq (Cardinal.add_eq_self ha)

def bitTestSortedGuest (ha : ℵ₀ ≤ a) : SortedSetCode P a :=
  normalizedSortedSet (fun _ => BitGuestLetter a) (fun _ => ⟨bitBottomLetter⟩)
    (fun _ => bitGuestLetter_card ha) (bitTestGuestRawOp T f i j)

theorem bitTestGuest_reads {b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (H : SortedSetCode P b)
    (h : SortedSetReceives (bitTestSortedGuest T f i j ha) H) :
    ∃ e : ∀ s, BitGuestLetter a ↪ H.carrier s, ∀ g v,
      H.operate g (fun k => e (P.input g k) (v k)) = e (P.output g) (bitTestGuestRawOp T f i j g v) :=
  normalizedSortedSet_read _ _ _ _ H h

theorem bitTestGuest_at (v : Fin (P.arity f) → BitGuestLetter a) (x y : Slot a)
    (hx : v i = leftBitLetter x) (hy : v j = rightBitLetter y) :
    bitTestGuestRawOp T f i j f v = bitOutputLetter (T (twoRecord x y)) := by
  simp [bitTestGuestRawOp,hx,hy,leftBitLetter,rightBitLetter]
end LowerSource

section LowerHost
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}} (H : SortedSetCode P b)
variable (f : P.Sym) (i j : Fin (P.arity f))

def bitHostDefault (s : P.sorts) : H.carrier s := ⟨(H.nonempty s).choose,(H.nonempty s).choose_spec⟩

abbrev BitHostParameters := (∀ k : Fin (P.arity f), H.carrier (P.input f k)) × H.carrier (P.output f)
abbrev BitHostRow := BitHostParameters H f × H.carrier (P.input f i)

theorem bitHostRow_card (hb : ℵ₀ ≤ b) : Cardinal.mk (BitHostRow H f i) ≤ b := by
  let code (v : ∀ k : Fin (P.arity f), H.carrier (P.input f k)) : Fin (P.arity f) → Slot b :=
    fun k => (v k).val
  have hcode : Function.Injective code := fun _ _ h => funext fun k => Subtype.ext (congrFun h k)
  have hg := (Cardinal.mk_le_of_injective hcode).trans (slot_card_power hb (P.arity f))
  have hA (s : P.sorts) : Cardinal.mk (H.carrier s) ≤ b :=
    (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)
  exact slot_card_pair hb (slot_card_pair hb hg (hA _)) (hA _)

def bitHostArguments (d : ∀ k, H.carrier (P.input f k)) (x : H.carrier (P.input f i))
    (y : H.carrier (P.input f j)) : ∀ k, H.carrier (P.input f k) :=
  fun k => if h : i = k then h ▸ x else if h : j = k then h ▸ y else d k

def bitRawReceive (r : BitHostRow H f i) (y : H.carrier (P.input f j)) : Bitslot.{u} :=
  ⟨decide (H.operate f (bitHostArguments H f i j r.1.1 r.2 y) = r.1.2)⟩

def bitTestArrayHost (hb : ℵ₀ ≤ b) : Array 2 b Bitslot.{u} :=
  letI : Nonempty (BitHostRow H f i) := ⟨((fun k => bitHostDefault H (P.input f k),bitHostDefault H (P.output f)),
    bitHostDefault H (P.input f i))⟩
  letI : Nonempty (H.carrier (P.input f j)) := ⟨bitHostDefault H (P.input f j)⟩
  fun v => bitRawReceive H f i j (Function.invFun (toOrdinalSlots (bitHostRow_card H f i hb)) (v 0))
    (Function.invFun Subtype.val (v 1))

theorem bitTestHost_recovers (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (hne : i ≠ j) (T : Array 2 a Bitslot.{u})
    (h : SortedSetReceives (bitTestSortedGuest T f i j ha) H) :
    ArrayReceives T (bitTestArrayHost H f i j hb) := by
  obtain ⟨e,he⟩ := bitTestGuest_reads T f i j ha H h
  let trueValue := e (P.output f) (bitOutputLetter (a:=a) ⟨true⟩)
  let dummy (k : Fin (P.arity f)) := e (P.input f k) bitBottomLetter
  let labelL (x : Slot a) : Slot b :=
    toOrdinalSlots (bitHostRow_card H f i hb) ((dummy,trueValue),e (P.input f i) (leftBitLetter x))
  let labelR (y : Slot a) : Slot b := (e (P.input f j) (rightBitLetter y)).val
  refine ⟨twoRecord labelL labelR,fun w => ?_⟩
  let : Nonempty (BitHostRow H f i) := ⟨((fun k => bitHostDefault H (P.input f k),bitHostDefault H (P.output f)),
    bitHostDefault H (P.input f i))⟩
  let : Nonempty (H.carrier (P.input f j)) := ⟨bitHostDefault H (P.input f j)⟩
  change bitRawReceive H f i j _
    (Function.invFun Subtype.val (labelR (w 1))) = T w
  change bitRawReceive H f i j (Function.invFun (toOrdinalSlots (bitHostRow_card H f i hb))
    (labelL (w 0))) (Function.invFun Subtype.val (labelR (w 1))) = T w
  unfold labelL labelR
  rw [Function.leftInverse_invFun (toOrdinalSlots (bitHostRow_card H f i hb)).injective,
      Function.leftInverse_invFun Subtype.val_injective]
  let v (k : Fin (P.arity f)) : BitGuestLetter a :=
    if i = k then leftBitLetter (w 0) else if j = k then rightBitLetter (w 1) else bitBottomLetter
  have hv : bitHostArguments H f i j dummy (e (P.input f i) (leftBitLetter (w 0)))
        (e (P.input f j) (rightBitLetter (w 1))) = (fun k => e (P.input f k) (v k)) := by
    funext k
    by_cases h₀ : i = k
    · subst k
      simp [bitHostArguments,v]
    · by_cases h₁ : j = k
      · subst k
        simp [bitHostArguments,v,h₀]
      · simp [bitHostArguments,v,h₀,h₁,dummy]
  change (⟨decide (H.operate f (bitHostArguments H f i j dummy _ _) = trueValue)⟩ : Bitslot.{u}) = T w
  rw [hv,he,bitTestGuest_at T f i j v (w 0) (w 1) (by simp [v]) (by simp [v,hne]),twoRecord_eta]
  unfold trueValue
  apply ULift.ext
  have ht : (e (P.output f) (bitOutputLetter (T w)) = e (P.output f) (bitOutputLetter ⟨true⟩)) ↔
      (T w).down = true := by
    constructor
    · intro h
      exact congrArg ULift.down (Sum.inr_injective (Sum.inr_injective ((e (P.output f)).injective h)))
    · intro h
      exact congrArg (fun x => e (P.output f) (bitOutputLetter x)) (ULift.ext h)
  simp only [ht]
  cases (T w).down <;> rfl
end LowerHost

theorem sorted_set_cover_forces_binary_colors {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (f : P.Sym) (hn : 2 ≤ P.arity f) (q : Cardinal.{u}) :
    SortedSetCover P a b q → ArrayCover 2 a b Bitslot.{u} q := by
  let i : Fin (P.arity f) := ⟨0,by omega⟩
  let j : Fin (P.arity f) := ⟨1,by omega⟩
  have hj : i ≠ j := fun h => by simpa [i,j] using congrArg Fin.val h
  exact cofinalAt_of_coding (fun T => bitTestSortedGuest T f i j ha)
    (fun H => bitTestArrayHost H f i j (ha.trans hab))
    (fun T H h => bitTestHost_recovers H f i j ha (ha.trans hab) hj T h) q

#print axioms sorted_set_cover_forces_binary_colors
end
end IU.Root.Ch17.JointGroups
