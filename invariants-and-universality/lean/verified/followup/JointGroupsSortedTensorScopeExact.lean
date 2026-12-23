module
public import JointGroupsSortedWeakFamilyExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev tensorInputSort (r : ℕ) := ULift.{u} (Fin r)
abbrev tensorOutputSort := PUnit.{u+1}

abbrev multiTensorSignature (r : ℕ) (hr : 0 < r) : SortedOperationSignature.{u} where
  sorts := ULift.{u} (Fin r) ⊕ PUnit.{u+1}
  Sym := PUnit.{u+1}
  arity := fun _ => r
  positive := fun _ => hr
  input := fun _ i => .inl ⟨i⟩
  output := fun _ => .inr PUnit.unit

abbrev MultiTensorNumber (r : ℕ) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | MultiTensorCover r a b q}

def MultiTensorCode.sorted {r : ℕ} (hr : 0 < r) {b : Cardinal.{u}} (A : MultiTensorCode r b) :
    SortedAddCode (multiTensorSignature r hr) b :=
  ⟨fun | .inl ⟨i⟩ => A.axis i | .inr _ => A.result,fun _ => A.tensor⟩

def SortedAddCode.toMultiTensor {r : ℕ} {hr : 0 < r} {b : Cardinal.{u}}
    (A : SortedAddCode (multiTensorSignature r hr) b) : MultiTensorCode r b :=
  ⟨fun i => A.carrier (.inl ⟨i⟩),A.carrier (.inr PUnit.unit),A.operate PUnit.unit⟩

theorem multiTensor_from_sorted_receives {r : ℕ} (hr : 0 < r) {a b : Cardinal.{u}}
    (A : MultiTensorCode r a) (H : SortedAddCode (multiTensorSignature r hr) b)
    (h : SortedOrdinaryReceives (A.sorted hr) H) : MultiTensorReceives A H.toMultiTensor := by
  obtain ⟨e,hE,hM⟩ := h
  exact ⟨fun i => e (.inl ⟨i⟩),e (.inr PUnit.unit),fun i => hE (.inl ⟨i⟩),hE (.inr PUnit.unit),hM PUnit.unit⟩

theorem multiTensor_to_sorted_receives {r : ℕ} (hr : 0 < r) {a b : Cardinal.{u}}
    (A : SortedAddCode (multiTensorSignature r hr) a) (H : MultiTensorCode r b)
    (h : MultiTensorReceives A.toMultiTensor H) : SortedOrdinaryReceives A (H.sorted hr) := by
  obtain ⟨e,f,hE,hF,hM⟩ := h
  refine ⟨fun | .inl ⟨i⟩ => e i | .inr .unit => f,fun | .inl ⟨i⟩ => hE i | .inr .unit => hF,fun | .unit => hM⟩

theorem multiTensor_cover_iff_sorted {r : ℕ} (hr : 0 < r) {a b q : Cardinal.{u}} :
    MultiTensorCover r a b q ↔ SortedOrdinaryCover (multiTensorSignature r hr) a b q :=
  ⟨cofinalAt_of_coding SortedAddCode.toMultiTensor (MultiTensorCode.sorted hr) (multiTensor_to_sorted_receives hr) q,
    cofinalAt_of_coding (MultiTensorCode.sorted hr) SortedAddCode.toMultiTensor (multiTensor_from_sorted_receives hr) q⟩

theorem multiTensor_weak_lower {r : ℕ} (hr : 0 < r) {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    WeakArrayNumber r a b ≤ MultiTensorNumber r a b := by
  obtain ⟨q,hq⟩ := binarySet_cover_exists hab
  have ho : SortedOrdinaryCover (multiTensorSignature r hr) a b q :=
    sortedOrdinary_cover_of_pure (sorted_pure_cover_of_binary ha hab q hq)
  have hn := (multiTensor_cover_iff_sorted hr).mpr ho
  exact coverNumber_antitone ⟨q,hn⟩ (fun q ht =>
    weak_array_cover_of_sorted_operation ha (P:=(multiTensorSignature r hr)) PUnit.unit q
      (sorted_set_le_sorted_ordinary ha q ((multiTensor_cover_iff_sorted hr).mp ht)))

theorem multiTensor_weak_eq {r : ℕ} (hr : 0 < r) {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hpow : b ^ ℵ₀ = b) : MultiTensorNumber r a b = WeakArrayNumber r a b := by
  have hT : MultiTensorNumber r a b = SortedOrdinaryNumber (multiTensorSignature r hr) a b :=
    congrArg sInf (Set.ext fun _ => multiTensor_cover_iff_sorted hr)
  rw [hT]
  exact (exact_no_output_reused_tensor_family (multiTensorSignature r hr) ha hab hpow
    ⟨fun _ => le_rfl,⟨PUnit.unit,rfl⟩⟩ (fun _ _ _ h => by cases h)).1

#print axioms multiTensor_weak_lower
#print axioms multiTensor_weak_eq
end
end IU.Root.Ch17.JointGroups
