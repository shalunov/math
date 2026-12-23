module
public import JointGroupsSortedSetNormalizeExact
public import UniformArrayWeakExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev MultiWeakGuestLetter (n : ℕ) (a : Cardinal.{u}) := (Fin n × Slot a) ⊕ Slot a

def multiWeakInputRead {n : ℕ} {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) : MultiWeakGuestLetter n a → Slot a
  | .inl p => p.2
  | .inr _ => zeroSlot ha

theorem multiWeakGuestLetter_card (n : ℕ) {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) :
    Cardinal.mk (MultiWeakGuestLetter n a) ≤ a := by
  have hp := slot_card_pair ha (X:=ULift.{u} (Fin n)) (Y:=Slot a)
    (by simpa only [Cardinal.mk_uLift,Cardinal.mk_fin,Cardinal.lift_natCast] using
      (Cardinal.natCast_le_aleph0 (n:=n)).trans ha) (Cardinal.mk_ord_toType a).le
  have hProd : Cardinal.mk (Fin n × Slot a) ≤ a := by
    rw [← Cardinal.mk_congr ((Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).prodCongr (Equiv.refl (Slot a)))]
    exact hp
  rw [MultiWeakGuestLetter, Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (add_le_add hProd (le_refl a)).trans_eq (Cardinal.add_eq_self ha)

section Lower
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a)
variable (f : P.Sym) (T : Array (P.arity f) a (Slot a))

def multiWeakGuestRawOp (g : P.Sym) (v : Fin (P.arity g) → MultiWeakGuestLetter (P.arity f) a) :
    MultiWeakGuestLetter (P.arity f) a :=
  if h : f = g then .inr (T (fun k => multiWeakInputRead ha (v (h ▸ k)))) else .inr (zeroSlot ha)

def multiWeakSortedGuest : SortedSetCode P a :=
  normalizedSortedSet (fun _ => MultiWeakGuestLetter (P.arity f) a)
    (fun _ => ⟨.inr (zeroSlot ha)⟩) (fun _ => multiWeakGuestLetter_card _ ha) (multiWeakGuestRawOp ha f T)

variable (H : SortedSetCode P b)

def multiWeakHostRead (s : P.sorts) (z : Slot b) : H.carrier s :=
  letI : Nonempty (H.carrier s) := ⟨⟨(H.nonempty s).choose,(H.nonempty s).choose_spec⟩⟩
  Function.invFun Subtype.val z

theorem multiWeakHostRead_right (s : P.sorts) (z : H.carrier s) :
    multiWeakHostRead H s z.val = z := by
  let : Nonempty (H.carrier s) := ⟨⟨(H.nonempty s).choose,(H.nonempty s).choose_spec⟩⟩
  unfold multiWeakHostRead
  exact Function.leftInverse_invFun Subtype.val_injective z

def multiWeakArrayHost : Array (P.arity f) b (Slot b) :=
  fun v => (H.operate f (fun i => multiWeakHostRead H (P.input f i) (v i))).val

theorem multiWeakArrayHost_recovers
    (hr : SortedSetReceives (multiWeakSortedGuest ha f T) H) :
    WeakArrayReceives T (multiWeakArrayHost f H) := by
  obtain ⟨e,he⟩ := normalizedSortedSet_read (fun _ => MultiWeakGuestLetter (P.arity f) a)
    (fun _ => ⟨.inr (zeroSlot ha)⟩) (fun _ => multiWeakGuestLetter_card _ ha) (multiWeakGuestRawOp ha f T) H hr
  let l (i : Fin (P.arity f)) (x : Slot a) := (e (P.input f i) (.inl (i,x))).val
  let r : Slot a ↪ Slot b := ⟨fun x => (e (P.output f) (.inr x)).val,fun _ _ h =>
    Sum.inr_injective ((e (P.output f)).injective (Subtype.ext h))⟩
  refine ⟨l,r,fun x => ?_⟩
  change (H.operate f (fun i => multiWeakHostRead H (P.input f i) (l i (x i)))).val =
    (e (P.output f) (.inr (T x))).val
  simp only [l,multiWeakHostRead_right,he,multiWeakGuestRawOp,dite_true,multiWeakInputRead]
end Lower

theorem weak_array_cover_of_sorted_operation {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (f : P.Sym) (q : Cardinal.{u}) :
    SortedSetCover P a b q → WeakArrayCover (P.arity f) a b q :=
  cofinalAt_of_coding (multiWeakSortedGuest ha f) (multiWeakArrayHost f)
    (fun _ H h => multiWeakArrayHost_recovers ha f _ H h) q

#print axioms weak_array_cover_of_sorted_operation
end
end IU.Root.Ch17.JointGroups
