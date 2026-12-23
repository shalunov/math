module
public import JointGroupsRationalKernelLowerExact
public import JointGroupsSortedClosedLiftExact
public import JointGroupsSameSigDisplayExact
public import JointGroupsSequencePaletteExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def JointBinarySetCover {I : Type u} (J : ExceptionIdeal I) (a b : I → Cardinal.{u}) (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i => BinarySetReceives (a:=a i) (b:=b i)) q

def JointSortedOrdinaryCover {I : Type u} (J : ExceptionIdeal I) (P : I → SortedOperationSignature.{u})
    (a b : I → Cardinal.{u}) (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i => SortedOrdinaryReceives (S:=P i) (a:=a i) (b:=b i)) q

theorem sorted_binary_ask_read_explicit {P : SortedOperationSignature.{u}} [Countable P.sorts] [Countable P.Sym]
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    ∃ (ask : SortedAddCode P a → BinarySetCode a) (read : BinarySetCode b → SortedAddCode P b),
      ∀ A H, BinarySetReceives (ask A) H → SortedPureReceives A (read H) := by
  obtain hE | hN := isEmpty_or_nonempty P.sorts
  · exact ⟨fun _ => normalizedBinarySet
      (X:=ULift.{u} Unit) (by simpa using (Cardinal.one_le_aleph0.trans ha)) (ULift.up ()) (fun _ _ => ULift.up ()),
      fun _ => emptySortedAddCode P b,fun A _ _ => emptySortedAddCode_receives A⟩
  · obtain ⟨n,hn⟩ := exists_injective_nat (WordOpIndex P)
    obtain ⟨t,ht⟩ := exists_injective_nat (P.sorts × CyclicLexeme.{u})
    let numbers : WordOpIndex P ↪ ℕ := ⟨n,hn⟩
    let tags : (P.sorts × CyclicLexeme.{u}) ↪ ℕ := ⟨t,ht⟩
    let hb := ha.trans hab
    let host (H : BinarySetCode b) (o : H.carrier) :=
      wordCutHost hb (seedWordReceiver numbers H o) (seedWordLabels tags H o)
    refine ⟨(fun A => seedBinaryGuest (wordSortedGuest A (sortedPresentation A ha) ha) ha numbers
      (seedMarkerAssignment A ha tags)),(fun H => poolSortedPureHost (host H) hb
      ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b))),fun A H h => ?_⟩
    obtain ⟨o,he⟩ := binarySeed_word_receives A ha tags numbers H hb h
    exact (poolSortedPureHost_receives (host H) hb _ o).comp he

theorem joint_sorted_pure_of_binary {I : Type u} (J : ExceptionIdeal I) (P : I → SortedOperationSignature.{u})
    [∀ i, Countable (P i).sorts] [∀ i, Countable (P i).Sym] {a b : I → Cardinal.{u}}
    (ha : ∀ i, ℵ₀ ≤ a i) (hab : ∀ i, a i ≤ b i) (q : Cardinal.{u}) :
    JointBinarySetCover J a b q → JointSortedPureCover J P a b q := by
  choose ask read h using fun i => sorted_binary_ask_read_explicit (P:=P i) (ha i) (hab i)
  exact joint_cover_of_coding J ask read h q

theorem joint_sorted_set_of_ordinary {I : Type u} (J : ExceptionIdeal I) (P : I → SortedOperationSignature.{u})
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (q : Cardinal.{u}) :
    JointSortedOrdinaryCover J P a b q → JointSortedSetCover J P a b q :=
  joint_cover_of_coding J (fun i A => freeSortedAddCode A (ha i)) (fun _ => SortedAddCode.forget)
    (fun i A H h => freeSortedAddCode_decodes A (ha i) H h) q

theorem joint_sorted_ordinary_of_pure {I : Type u} (J : ExceptionIdeal I)
    (P : I → SortedOperationSignature.{u}) {a b : I → Cardinal.{u}} (q : Cardinal.{u}) :
    JointSortedPureCover J P a b q → JointSortedOrdinaryCover J P a b q :=
  joint_cover_of_coding J (fun _ => id) (fun _ => id) (fun _ _ _ h => h.toOrdinary) q

theorem joint_binary_set_cover_exists {I : Type u} (J : ExceptionIdeal I)
    {a b : I → Cardinal.{u}} (hab : ∀ i, a i ≤ b i) : ∃ q, JointBinarySetCover J a b q := by
  have h (i : I) (A : BinarySetCode (a i)) : ∃ H, BinarySetReceives A (b:=b i) H := by
    obtain ⟨q,F,_,hc⟩ := binarySet_cover_exists (hab i)
    obtain ⟨H,_,hr⟩ := hc A
    exact ⟨H,hr⟩
  choose H hH using h
  refine ⟨Cardinal.mk (∀ i, BinarySetCode (b i)),Set.univ,Cardinal.mk_univ.le,fun A => ?_⟩
  exact ⟨fun i => H i (A i),Set.mem_univ _,outside_mono J (fun i _ => hH i (A i)) (show CoversOutside J
    (fun _ => True) from by simpa [CoversOutside] using J.empty_mem)⟩

theorem joint_setCover_exists {I : Type u} (J : ExceptionIdeal I) (X : I → Type u)
    {a b : I → Cardinal.{u}} (hab : ∀ i, a i ≤ b i) : ∃ q, SetCover J X a b q := by
  refine ⟨Cardinal.mk (∀ i, SmallSubset (X i) (b i)),Set.univ,Cardinal.mk_univ.le,fun S => ?_⟩
  exact ⟨fun i => ⟨(S i).val,(S i).property.trans (hab i)⟩,Set.mem_univ _,outside_mono J
    (fun _ _ => Set.Subset.rfl) (show CoversOutside J (fun _ => True) from by simpa [CoversOutside] using J.empty_mem)⟩

end
end IU.Root.Ch17.JointGroups
