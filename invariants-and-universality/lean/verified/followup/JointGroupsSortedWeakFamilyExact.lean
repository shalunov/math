module
public import JointGroupsSortedWeakReceiveExact
public import JointGroupsSortedWeakLowerExact
public import JointGroupsSameSigDisplayExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def HasLargestArity (P : SortedOperationSignature.{u}) (r : ℕ) : Prop :=
  (∀ f, P.arity f ≤ r) ∧ ∃ f, P.arity f = r

theorem weakArray_cover_nonempty {r : ℕ} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    ∃ q, WeakArrayCover r a b q := by
  let : Nonempty (Slot a) := slot_nonempty ha
  obtain ⟨q,hq⟩ := arrayCover_has_some (r:=r) (X:=Slot a) ha hab
  exact ⟨q,fixed_array_to_weak hab hq⟩

theorem weak_cover_iff_sorted_family (P : SortedOperationSignature.{u}) [Countable P.sorts] [Countable P.Sym]
    {r : ℕ} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b) (hR : HasLargestArity P r)
    (hNo : NoOutputReused P) (q : Cardinal.{u}) :
    WeakArrayCover r a b q ↔ SortedSetCover P a b q := by
  obtain ⟨hMax,⟨f,hf⟩⟩ := hR
  let : Nonempty P.Sym := ⟨f⟩
  have hr : 0 < r := hf ▸ P.positive f
  exact ⟨sorted_cover_of_packed_weak ha hab hr hMax hNo hpow q,
    fun h => hf ▸ weak_array_cover_of_sorted_operation ha f q h⟩

theorem exact_no_output_reused_tensor_family (P : SortedOperationSignature.{u}) [Countable P.sorts] [Countable P.Sym]
    {r : ℕ} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b) (hR : HasLargestArity P r)
    (hNo : NoOutputReused P) :
    SortedOrdinaryNumber P a b = WeakArrayNumber r a b ∧ SortedPureNumber P a b = WeakArrayNumber r a b := by
  have ht : WeakArrayNumber r a b = SortedSetNumber P a b :=
    congrArg sInf (Set.ext fun q => weak_cover_iff_sorted_family P ha hab hpow hR hNo q)
  obtain ⟨h₁,h₂⟩ := (preserving_signature_exact P ha hab).2.1 hpow
  exact ⟨h₁.symm.trans ht.symm,h₂.symm.trans ht.symm⟩

#print axioms exact_no_output_reused_tensor_family
end
end IU.Root.Ch17.JointGroups
