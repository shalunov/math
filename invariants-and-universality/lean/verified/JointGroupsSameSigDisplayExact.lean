module
public import JointGroupsSortedClosedLiftExact
public import JointGroupsSortedReturnBankExact
public import JointGroupsSortedFreeExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def SortedSetNumber (P : SortedOperationSignature.{u}) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | SortedSetCover P a b q}
def SortedOrdinaryNumber (P : SortedOperationSignature.{u}) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | SortedOrdinaryCover P a b q}
def SortedPureNumber (P : SortedOperationSignature.{u}) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | SortedPureCover P a b q}
def BinarySetNumber (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | BinarySetCover a b q}

theorem binarySet_cover_exists {a b : Cardinal.{u}} (hab : a ≤ b) :
    ∃ q, BinarySetCover a b q := by
  refine ⟨Cardinal.mk (BinarySetCode b),Set.univ,by rw [Cardinal.mk_univ],fun A => ?_⟩
  have hA : Cardinal.mk A.carrier ≤ b := ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a)).trans hab
  let x : A.carrier := ⟨A.nonempty.choose,A.nonempty.choose_spec⟩
  let N := normalizedSortIso hA
  refine ⟨normalizedBinarySet hA x A.mul,Set.mem_univ _,N.toEmbedding,fun x y => ?_⟩
  change N (A.mul (N.symm (N x)) (N.symm (N y))) = _
  simp only [Equiv.symm_apply_apply]
  rfl

theorem sortedOrdinary_cover_of_pure {P : SortedOperationSignature.{u}} {a b q : Cardinal.{u}} :
    SortedPureCover P a b q → SortedOrdinaryCover P a b q := by
  rintro ⟨S,hS,h⟩
  exact ⟨S,hS,fun A => let ⟨H,hH,hAH⟩ := h A; ⟨H,hH,hAH.toOrdinary⟩⟩

theorem coverNumber_antitone {A B : Cardinal.{u} → Prop} (hA : ∃ q, A q) (h : ∀ q, A q → B q) :
    sInf {q | B q} ≤ sInf {q | A q} := by
  have hi : sInf {q | A q} ∈ {q | A q} := csInf_mem hA
  exact csInf_le (OrderBot.bddBelow _) (h _ hi)

theorem preserving_signature_exact (P : SortedOperationSignature.{u}) [Countable P.sorts] [Countable P.Sym]
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    (SortedSetNumber P a b ≤ SortedOrdinaryNumber P a b ∧
      SortedOrdinaryNumber P a b ≤ SortedPureNumber P a b ∧
      SortedPureNumber P a b ≤ BinarySetNumber a b) ∧
    (b ^ ℵ₀ = b →
      SortedSetNumber P a b = SortedOrdinaryNumber P a b ∧
      SortedSetNumber P a b = SortedPureNumber P a b) ∧
    (SortedReturns P →
      SortedSetNumber P a b = BinarySetNumber a b ∧
      SortedOrdinaryNumber P a b = BinarySetNumber a b ∧
      SortedPureNumber P a b = BinarySetNumber a b) := by
  obtain ⟨q,hq⟩ := binarySet_cover_exists hab
  have hP := sorted_pure_cover_of_binary (P:=P) ha hab q hq
  have hO := sortedOrdinary_cover_of_pure hP
  have hS := sorted_set_le_sorted_pure ha q hP
  have h1 : SortedSetNumber P a b ≤ SortedOrdinaryNumber P a b :=
    coverNumber_antitone ⟨q,hO⟩ (fun q h => sorted_set_le_sorted_ordinary ha q h)
  have h2 : SortedOrdinaryNumber P a b ≤ SortedPureNumber P a b :=
    coverNumber_antitone ⟨q,hP⟩ (fun _ h => sortedOrdinary_cover_of_pure h)
  have h3 : SortedPureNumber P a b ≤ BinarySetNumber a b :=
    coverNumber_antitone ⟨q,hq⟩ (fun q h => sorted_pure_cover_of_binary ha hab q h)
  refine ⟨⟨h1,h2,h3⟩,fun H => ?_,fun H => ?_⟩
  · have h4 : SortedPureNumber P a b ≤ SortedSetNumber P a b :=
      coverNumber_antitone ⟨q,hS⟩ (fun q h => sorted_pure_cover_of_set_countablyClosed ha hab H q h)
    exact ⟨le_antisymm h1 (h2.trans h4),le_antisymm (h1.trans h2) h4⟩
  · have h4 : BinarySetNumber a b ≤ SortedSetNumber P a b :=
      coverNumber_antitone ⟨q,hS⟩ (fun q h => binary_cover_of_sorted_return ha hab q H h)
    exact ⟨le_antisymm (h1.trans (h2.trans h3)) h4,
      le_antisymm (h2.trans h3) (h4.trans h1),le_antisymm h3 (h4.trans (h1.trans h2))⟩

abbrev oneSortedBinarySignature : SortedOperationSignature.{u} where
  sorts := PUnit.{u+1}
  Sym := PUnit.{u+1}
  arity := fun _ => 2
  positive := fun _ => by decide
  input := fun _ _ => PUnit.unit
  output := fun _ => PUnit.unit

theorem single_binary_signature_returns : SortedReturns (oneSortedBinarySignature.{u}) := by
  refine ⟨PUnit.unit,0,1,by decide,⟨0,SortedRoute.start⟩,⟨0,SortedRoute.start⟩⟩

theorem binary_additive_signature_number {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    SortedOrdinaryNumber oneSortedBinarySignature a b = BinarySetNumber a b ∧
    SortedPureNumber oneSortedBinarySignature a b = BinarySetNumber a b :=
  ((preserving_signature_exact oneSortedBinarySignature ha hab).2.2 single_binary_signature_returns).2

#print axioms preserving_signature_exact
#print axioms binary_additive_signature_number
end
end IU.Root.Ch17.JointGroups
