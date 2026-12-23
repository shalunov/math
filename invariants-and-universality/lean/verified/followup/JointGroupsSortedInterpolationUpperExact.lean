module
public import JointGroupsSortedRetainedJointExact
public import JointGroupsSortedClosedLiftExact
public import JointGroupsTableTensorBoundsExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Local
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a)
variable (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b)

def sortedClosedWordAsk (A : SortedAddCode P a) : SortedSetCode P a :=
  duplicateGuestTransport (copyWordGuest A (sortedPresentation A ha) ha) ha

def sortedClosedWordRead [Countable P.sorts] [Countable P.Sym] (H : SortedSetCode P b) :
    SortedAddCode P b :=
  if hp : Nonempty P.sorts then
    letI : Nonempty P.sorts := hp
    let B := wordCopyReceiver (duplicateHostTransport H hpow)
    let C (marker : P.sorts → CyclicLexeme.{u} → Slot b) := countablyClosedWordHost hb hpow B marker
    poolSortedPureHost C hb (wordLabelGuesses_card hb hpow)
  else
    letI : IsEmpty P.sorts := not_nonempty_iff.mp hp
    emptySortedAddCode P b

theorem sortedClosedWordRead_receives [Countable P.sorts] [Countable P.Sym] (A : SortedAddCode P a)
    (H : SortedSetCode P b) (h : SortedSetReceives (sortedClosedWordAsk ha A) H) :
    SortedPureReceives A (sortedClosedWordRead hb hpow H) := by
  by_cases hp : Nonempty P.sorts
  · simp only [sortedClosedWordRead,dite_eq_left hp]
    let Q := sortedPresentation A ha
    let C := duplicateHostTransport H hpow
    obtain ⟨e,he⟩ := copyWordGuest_reads A Q C ha (duplicate_transport_reads ha hpow (copyWordGuest A Q ha) H h)
    exact (poolSortedPureHost_receives (fun marker => countablyClosedWordHost hb hpow (wordCopyReceiver C) marker)
      hb _ (wordReadMarkers A Q (wordCopyReceiver C) e)).comp
      (countablyClosedWordHost_receives A (sortedStages A ha) Q hb hpow (wordCopyReceiver C) e he)
  · simp only [sortedClosedWordRead,dite_eq_right hp]
    let : IsEmpty P.sorts := not_nonempty_iff.mp hp
    exact emptySortedAddCode_receives A
end Local

theorem joint_sorted_lift_big {I : Type u} (J : ExceptionIdeal I)
    (P : I → SortedOperationSignature.{u}) [∀ i, Countable (P i).sorts] [∀ i, Countable (P i).Sym]
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hab : ∀ i, a i ≤ b i)
    (q : Cardinal.{u}) : JointSortedSetCover J P a b q →
    JointSortedPureCover J P a (fun i => b i ^ ℵ₀) q := by
  let hb (i : I) := (ha i).trans ((hab i).trans (le_countable_power (b i)))
  exact joint_cover_of_coding J
    (fun i => sortedClosedWordAsk (ha i))
    (fun i H => sortedClosedWordRead (hb i) (countable_power_idempotent (b i))
      (enlargeSortedSetHost (le_countable_power (b i)) H))
    (fun i A H h => sortedClosedWordRead_receives (ha i) (hb i) (countable_power_idempotent (b i)) A _
      (enlargeSortedSetHost_receives (le_countable_power (b i)) _ H h)) q

theorem joint_interpolation_product_upper {I : Type u} (J : ExceptionIdeal I)
    (P : I → SortedOperationSignature.{u}) [∀ i, Countable (P i).sorts] [∀ i, Countable (P i).Sym]
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hab : ∀ i, a i ≤ b i)
    {p q : Cardinal.{u}} (h : JointSortedSetCover J P a b p)
    (hL : SetCover J (fun i => (b i ^ ℵ₀).ord.ToType) a b q) :
    JointSortedPureCover J P a b (p*q) :=
  joint_sorted_pure_retained_cover J P ha (fun i => (ha i).trans (hab i))
    (fun i => (ha i).trans ((hab i).trans (le_countable_power (b i)))) (joint_sorted_lift_big J P ha hab p h) hL

#print axioms joint_interpolation_product_upper
end
end IU.Root.Ch17.JointGroups
