module
public import JointGroupsSortedSeedCapacityExact
public import JointGroupsSortedWordCutExact
public import JointGroupsSortedPurePoolExact
public import JointGroupsArbitraryCyclicStagesExact

@[expose] public section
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

section Code
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
variable (A : SortedAddCode P a) (ha : ℵ₀ ≤ a)
local instance binaryLiftGuestGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup

def sortedStages (s : P.sorts) : AdditiveStages (A.carrier s).verts :=
  (abelian_has_cyclic_stages ha (abBounded_size (A.carrier s))).choose

def sortedPresentation (s : P.sorts) : StageCyclicPresentation
    (A.carrier s).verts (sortedStages A ha s) a :=
  (abelian_has_cyclic_stages ha (abBounded_size (A.carrier s))).choose_spec.some

variable (tags : (P.sorts × CyclicLexeme.{u}) ↪ ℕ)

def normalizedWordMarker (s : P.sorts) (c : CyclicLexeme.{u}) :
    SortedGuestName (wordSortedGuest A (sortedPresentation A ha) ha) :=
  ⟨s,normalizedSortIso (sortedWordLetter_card A (sortedPresentation A ha) ha s) (.inl (.inr c))⟩

def seedMarkerAssignment (n : ℕ) :
    Option (SortedGuestName (wordSortedGuest A (sortedPresentation A ha) ha)) :=
  if h : ∃ z, tags z = n then some (normalizedWordMarker A ha h.choose.1 h.choose.2) else none

theorem seedMarkerAssignment_reads (s : P.sorts) (c : CyclicLexeme.{u}) :
    seedMarkerAssignment A ha tags (tags (s,c)) = some (normalizedWordMarker A ha s c) := by
  have h : ∃ z, tags z = tags (s,c) := ⟨_,rfl⟩
  simp only [seedMarkerAssignment,dite_eq_left h,tags.injective h.choose_spec]

variable (numbers : WordOpIndex P ↪ ℕ) (H : BinarySetCode b) (o : H.carrier)

def seedWordReceiver : SortedSetCode (wordExpansionSig P) b :=
  ⟨fun _ => H.carrier,fun _ => H.nonempty,fun f x => seedOpTerm numbers H.mul o f x⟩

def seedWordLabels (s : P.sorts) (c : CyclicLexeme.{u}) : Slot b :=
  (seedConstantTerm H.mul o (tags (s,c))).val

theorem binarySeed_word_receives [Countable P.sorts] [Countable P.Sym] [Nonempty P.sorts]
    (hb : ℵ₀ ≤ b)
    (hr : BinarySetReceives
      (seedBinaryGuest (wordSortedGuest A (sortedPresentation A ha) ha) ha numbers
        (seedMarkerAssignment A ha tags)) H) :
    ∃ o, SortedPureReceives A (wordCutHost hb (seedWordReceiver numbers H o) (seedWordLabels tags H o)) := by
  let Q := sortedPresentation A ha
  obtain ⟨o,d,hd,hm⟩ := seedBinaryGuest_reads (wordSortedGuest A Q ha) ha numbers
    (seedMarkerAssignment A ha tags) H hr
  let N (s : P.sorts) := normalizedSortIso (sortedWordLetter_card A Q ha s)
  let e (s : P.sorts) : SortedWordLetter A Q s ↪ (seedWordReceiver numbers H o).carrier s :=
    (N s).toEmbedding.trans (d s)
  have he : WordReceipt A Q (seedWordReceiver numbers H o) e := by
    intro f x
    have h := hd f (fun i => N ((wordExpansionSig P).input f i) (x i))
    change (seedWordReceiver numbers H o).operate f
      (fun i => e ((wordExpansionSig P).input f i) (x i)) =
      e ((wordExpansionSig P).output f) (wordGuestOperation A Q f
        (fun i => (N ((wordExpansionSig P).input f i)).symm (N ((wordExpansionSig P).input f i) (x i)))) at h
    simpa only [Equiv.symm_apply_apply] using h
  have hl : seedWordLabels tags H o = wordReadMarkers A Q (seedWordReceiver numbers H o) e := by
    funext s c
    have h := hm (tags (s,c)) (normalizedWordMarker A ha s c) (seedMarkerAssignment_reads A ha tags s c)
    exact congrArg Subtype.val h
  exact ⟨o,hl ▸ wordCutHost_receives A Q hb (seedWordReceiver numbers H o) e he⟩
end Code

theorem sorted_pure_cover_of_binary {P : SortedOperationSignature.{u}}
    [Countable P.sorts] [Countable P.Sym] {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (q : Cardinal.{u}) : BinarySetCover a b q → SortedPureCover P a b q := by
  obtain hE | hN := isEmpty_or_nonempty P.sorts
  · exact cofinalAt_of_coding (fun _ => normalizedBinarySet
      (X:=ULift.{u} Unit) (by simpa using (Cardinal.one_le_aleph0.trans ha)) (ULift.up ()) (fun _ _ => ULift.up ()))
      (fun _ => emptySortedAddCode P b) (fun A _ _ => emptySortedAddCode_receives A) q
  · obtain ⟨n,hn⟩ := exists_injective_nat (WordOpIndex P)
    obtain ⟨t,ht⟩ := exists_injective_nat (P.sorts × CyclicLexeme.{u})
    let numbers : WordOpIndex P ↪ ℕ := ⟨n,hn⟩
    let tags : (P.sorts × CyclicLexeme.{u}) ↪ ℕ := ⟨t,ht⟩
    let hb := ha.trans hab
    let host (H : BinarySetCode b) (o : H.carrier) :=
      wordCutHost hb (seedWordReceiver numbers H o) (seedWordLabels tags H o)
    refine cofinalAt_of_coding (fun A => seedBinaryGuest (wordSortedGuest A (sortedPresentation A ha) ha) ha numbers
      (seedMarkerAssignment A ha tags)) (fun H => poolSortedPureHost (host H) hb
      ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b))) (fun A H h => ?_) q
    obtain ⟨o,he⟩ := binarySeed_word_receives A ha tags numbers H hb h
    exact (poolSortedPureHost_receives (host H) hb _ o).comp he

#print axioms sorted_pure_cover_of_binary
end
end IU.Root.Ch17.JointGroups
