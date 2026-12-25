import IU1581G3ReplaySortedWeakExact
import Mathlib.Data.Nat.Pairing
import JointGroupsSortedWordReceiptExact
import IU1581G3ReplaySortedGeneratedPoolExact
import JointGroupsArbitraryCyclicStagesExact

set_option autoImplicit false

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def countableSignatureCopies (S : SortedOperationSignature.{u}) : SortedOperationSignature.{u} :=
  ⟨S.sorts,S.Sym × ℕ,fun f => S.arity f.1,fun f => S.positive f.1,
    fun f i => S.input f.1 i,fun f => S.output f.1⟩

def distinguishedInput (S : SortedOperationSignature.{u}) (f : S.Sym) : Fin (S.arity f) :=
  ⟨0,S.positive f⟩

section DuplicateGuest
variable {S : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedSetCode (countableSignatureCopies S) a)

theorem duplicateGuest_size (ha : ℵ₀ ≤ a) (s : S.sorts) : Cardinal.mk (A.carrier s × ℕ) ≤ a := by
  rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0]
  exact (mul_le_mul' ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType _)) ha)
    |>.trans_eq (Cardinal.mul_eq_self ha)

def duplicateGuestOp (f : S.Sym) (x : ∀ i, A.carrier (S.input f i) × ℕ) :
    A.carrier (S.output f) × ℕ :=
  let t := Nat.unpair (x (distinguishedInput S f)).2
  (A.operate (f,t.1) (fun i => (x i).1),t.2)

def duplicateGuestTransport (ha : ℵ₀ ≤ a) : SortedSetCode S a :=
  normalizedSortedSet (fun s => A.carrier s × ℕ)
    (fun s => ⟨(⟨(A.nonempty s).choose,(A.nonempty s).choose_spec⟩,0)⟩)
    (duplicateGuest_size A ha) (duplicateGuestOp A)
end DuplicateGuest

section DuplicateHost
variable {S : SortedOperationSignature.{u}} {b : Cardinal.{u}} (H : SortedSetCode S b)

theorem duplicateHost_size (hpow : b ^ ℵ₀ = b) (s : S.sorts) :
    Cardinal.mk (ℕ → H.carrier s) ≤ b := by
  rw [Cardinal.mk_arrow,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0]
  exact (Cardinal.power_le_power_right ((Cardinal.mk_subtype_le _).trans_eq
    (Cardinal.mk_ord_toType _))).trans_eq hpow

def duplicateHostOp (f : (countableSignatureCopies S).Sym) (x : ∀ i, ℕ → H.carrier (S.input f.1 i)) :
    ℕ → H.carrier (S.output f.1) :=
  fun k => H.operate f.1 (fun i => x i (if i = distinguishedInput S f.1 then Nat.pair f.2 k else 0))

def duplicateHostTransport (hpow : b ^ ℵ₀ = b) : SortedSetCode (countableSignatureCopies S) b :=
  normalizedSortedSet (fun s => ℕ → H.carrier s)
    (fun s => ⟨fun _ => ⟨(H.nonempty s).choose,(H.nonempty s).choose_spec⟩⟩)
    (duplicateHost_size H hpow) (duplicateHostOp H)
end DuplicateHost

theorem duplicate_transport_reads {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hpow : b ^ ℵ₀ = b) (A : SortedSetCode (countableSignatureCopies S) a)
    (H : SortedSetCode S b) (h : SortedSetReceives (duplicateGuestTransport A ha) H) :
    SortedSetReceives A (duplicateHostTransport H hpow) := by
  obtain ⟨e,he⟩ := normalizedSortedSet_read _ _ (duplicateGuest_size A ha) (duplicateGuestOp A) H h
  let f (s : S.sorts) : A.carrier s ↪ (ℕ → H.carrier s) :=
    ⟨fun x k => e s (x,k),fun x y hxy => congrArg Prod.fst ((e s).injective (congrFun hxy 0))⟩
  refine into_normalizedSortedSet A _ _ (duplicateHost_size H hpow) (duplicateHostOp H) f ?_
  intro g x
  funext k
  let y (i : Fin (S.arity g.1)) : A.carrier (S.input g.1 i) × ℕ :=
    (x i,if i = distinguishedInput S g.1 then Nat.pair g.2 k else 0)
  have hy : Nat.unpair (y (distinguishedInput S g.1)).2 = (g.2,k) := by
    unfold y
    rw [ite_eq_left rfl,Nat.unpair_pair]
  have h' := he g.1 y
  change H.operate g.1 (fun i => e (S.input g.1 i) (y i)) =
    e (S.output g.1) (A.operate g x,k)
  change H.operate g.1 (fun i => e (S.input g.1 i) (y i)) =
    e (S.output g.1) (A.operate (g.1,(Nat.unpair (y (distinguishedInput S g.1)).2).1)
      (fun i => (y i).1),(Nat.unpair (y (distinguishedInput S g.1)).2).2) at h'
  rw [hy] at h'
  exact h'

theorem sorted_countable_duplication {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hpow : b ^ ℵ₀ = b) (q : Cardinal.{u}) :
    SortedSetCover S a b q → SortedSetCover (countableSignatureCopies S) a b q :=
  cofinalAt_of_coding (fun A => duplicateGuestTransport A ha) (fun H => duplicateHostTransport H hpow)
    (fun A H => duplicate_transport_reads ha hpow A H) q

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev WordDigits := ℕ × ℕ × ℕ × Fin 3
def wordDigitNumber : WordDigits ↪ ℕ :=
  ⟨(exists_injective_nat WordDigits).choose,(exists_injective_nat WordDigits).choose_spec⟩

def wordDigitOf (t : ℕ) : WordDigits := Function.invFun wordDigitNumber t

theorem wordDigit_of_number (w : WordDigits) : wordDigitOf (wordDigitNumber w) = w :=
  Function.leftInverse_invFun wordDigitNumber.injective w

section Copies
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}} (A : SortedAddCode P a)
local instance wordCopiesGuestGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup
variable {S : ∀ s, AdditiveStages (A.carrier s).verts}
variable (Q : ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)

def copyGuestRawOp (f : (countableSignatureCopies P).Sym) :
    (∀ i, SortedWordLetter A Q (P.input f.1 i)) → SortedWordLetter A Q (P.output f.1) :=
  wordGuestOperation A Q (.inl (f.1,wordDigitOf f.2))

def copyWordGuest (ha : ℵ₀ ≤ a) : SortedSetCode (countableSignatureCopies P) a :=
  normalizedSortedSet (fun s => SortedWordLetter (P:=P) A Q s)
    (fun _ => ⟨.inl (.inr cyclicEnd)⟩) (sortedWordLetter_card A Q ha) (copyGuestRawOp A Q)

variable (H : SortedSetCode (countableSignatureCopies P) b)

def wordCopyReceiver : SortedSetCode (wordExpansionSig P) b :=
  ⟨H.carrier,H.nonempty,fun f => match f with
  | .inl (f,d) => fun x => H.operate (f,wordDigitNumber d) x
  | .inr _ => fun x => x (show Fin 1 from 0)⟩

theorem copyWordGuest_reads (ha : ℵ₀ ≤ a) (h : SortedSetReceives (copyWordGuest A Q ha) H) :
    ∃ e : ∀ s, SortedWordLetter A Q s ↪ (wordCopyReceiver H).carrier s,
      WordOpReceipt A Q (wordCopyReceiver H) e := by
  obtain ⟨e,he⟩ := normalizedSortedSet_read (S:=countableSignatureCopies P) (fun s => SortedWordLetter (P:=P) A Q s)
    (fun _ => ⟨.inl (.inr cyclicEnd)⟩) (sortedWordLetter_card A Q ha) (copyGuestRawOp A Q) H h
  refine ⟨e,fun f n m j k x => ?_⟩
  have hl := he (f,wordDigitNumber (n,m,j,k)) x
  change H.operate (f,wordDigitNumber (n,m,j,k)) (fun i => e (P.input f i) (x i)) =
    e (P.output f) (wordGuestOperation A Q (.inl (f,wordDigitOf (wordDigitNumber (n,m,j,k)))) x) at hl
  rw [wordDigit_of_number] at hl
  exact hl
end Copies

def countablyClosedWordHost {P : SortedOperationSignature.{u}} {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (hpow : b ^ ℵ₀ = b) (H : SortedSetCode (wordExpansionSig P) b)
    (marker : P.sorts → CyclicLexeme.{u} → Slot b) : SortedAddCode P b :=
  normalizedSortedAdd (fun _ => CommonSequenceGroup b) (fun _ => (wordBig_bound hb).trans_eq hpow)
    (wordTargetOperation H marker)

theorem countablyClosedWordHost_receives {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedAddCode P a)
    (S : letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
      ∀ s, AdditiveStages (A.carrier s).verts)
    (Q : letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
      ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)
    (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b) (H : SortedSetCode (wordExpansionSig P) b)
    (e : ∀ s, SortedWordLetter A Q s ↪ H.carrier s) (he : WordOpReceipt A Q H e) :
    SortedPureReceives A (countablyClosedWordHost hb hpow H (wordReadMarkers A Q H e)) :=
  into_normalizedSortedAdd A _ _ _ (wordReadEmbed A Q H e)
    (wordReadEmbed_pure A Q H e) (wordTargetOperation_matches A Q H e he)

theorem wordLabelGuesses_card {P : SortedOperationSignature.{u}} [Countable P.sorts]
    {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b) :
    Cardinal.mk (P.sorts → CyclicLexeme.{u} → Slot b) ≤ b := by
  let e : (P.sorts → CyclicLexeme.{u} → Slot b) ≃ ((P.sorts × CyclicLexeme.{u}) → Slot b) :=
    ⟨fun f x => f x.1 x.2,fun f s c => f (s,c),fun _ => rfl,fun f => funext (fun ⟨s,c⟩ => rfl)⟩
  rw [Cardinal.mk_congr e,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le hb)) Cardinal.mk_le_aleph0).trans_eq hpow

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def emptySortedAddCode (P : SortedOperationSignature.{u}) [IsEmpty P.sorts] (b : Cardinal.{u}) :
    SortedAddCode P b :=
  ⟨fun s => isEmptyElim s,fun f => isEmptyElim (P.output f)⟩

theorem emptySortedAddCode_receives {P : SortedOperationSignature.{u}} [IsEmpty P.sorts]
    {a b : Cardinal.{u}} (A : SortedAddCode P a) :
    SortedPureReceives A (emptySortedAddCode P b) :=
  ⟨fun s => isEmptyElim s,fun s => isEmptyElim s,fun f => False.elim (IsEmpty.false (P.output f))⟩

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Code
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
variable (A : SortedAddCode P a) (ha : ℵ₀ ≤ a)
local instance binaryLiftGuestGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup

def sortedStages (s : P.sorts) : AdditiveStages (A.carrier s).verts :=
  (abelian_has_cyclic_stages ha (abBounded_size (A.carrier s))).choose

def sortedPresentation (s : P.sorts) : StageCyclicPresentation
    (A.carrier s).verts (sortedStages A ha s) a :=
  (abelian_has_cyclic_stages ha (abBounded_size (A.carrier s))).choose_spec.some
end Code

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem sorted_pure_cover_of_set_countablyClosed {P : SortedOperationSignature.{u}}
    [Countable P.sorts] [Countable P.Sym] {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hpow : b ^ ℵ₀ = b) (q : Cardinal.{u}) : SortedSetCover P a b q → SortedPureCover P a b q := by
  obtain hE | hN := isEmpty_or_nonempty P.sorts
  · exact cofinalAt_of_coding (fun (A : SortedAddCode P a) => A.forget)
      (fun _ => emptySortedAddCode P b) (fun A _ _ => emptySortedAddCode_receives A) q
  · intro h
    have hc := sorted_countable_duplication ha hpow q h
    let hb := ha.trans hab
    let host (H : SortedSetCode (countableSignatureCopies P) b) (marker : P.sorts → CyclicLexeme.{u} → Slot b) :=
      countablyClosedWordHost hb hpow (wordCopyReceiver H) marker
    apply cofinalAt_of_coding (fun A => copyWordGuest A (sortedPresentation A ha) ha)
      (fun H => poolSortedPureHost (host H) hb (wordLabelGuesses_card hb hpow)) _ q hc
    intro A H hr
    let Q := sortedPresentation A ha
    obtain ⟨e,he⟩ := copyWordGuest_reads A Q H ha hr
    exact (poolSortedPureHost_receives (host H) hb _ (wordReadMarkers A Q (wordCopyReceiver H) e)).comp
      (countablyClosedWordHost_receives A (sortedStages A ha) Q hb hpow (wordCopyReceiver H) e he)

end
end IU.Root.Ch17.JointGroups

end

section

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

/-- Fixed host transformation at the actual finite tensor signature. The family budget
is unchanged and the same weak array host is used for all guests it receives. -/
theorem weakArrayCover_gives_sortedPureActualTensor {r : ℕ} (hr : 0 < r)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hpow : b ^ ℵ₀ = b) (q : Cardinal.{u}) :
    WeakArrayCover r a b q → SortedPureCover (multiTensorSignature r hr) a b q := by
  let _ : Countable (multiTensorSignature r hr).sorts := by
    change Countable (ULift.{u} (Fin r) ⊕ PUnit.{u+1})
    infer_instance
  let _ : Countable (multiTensorSignature r hr).Sym := by
    change Countable PUnit.{u+1}
    infer_instance
  intro h
  apply sorted_pure_cover_of_set_countablyClosed ha hab hpow q
  exact cofinalAt_of_coding (tensorSet_weakAsk hr ha)
    (tensorSet_weakRead hr (ha.trans hab))
    (fun A F hAF => tensorSet_weakRead_receives hr ha A (ha.trans hab) F hab hAF) q h

end
end IU.Root.Ch17.JointGroups

end

#print axioms IU.Root.Ch17.JointGroups.sorted_pure_cover_of_set_countablyClosed
#print axioms IU.Root.Ch17.JointGroups.weakArrayCover_gives_sortedPureActualTensor
