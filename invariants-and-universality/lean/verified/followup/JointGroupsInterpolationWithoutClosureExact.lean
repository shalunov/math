module
public import JointGroupsSortedInterpolationSpecialExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev SubsetNumber (X : Type u) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | CofinalAt (fun (S : SmallSubset X a) (T : SmallSubset X b) => S.val ⊆ T.val) q}

theorem tensor_interpolation_individual {r : ℕ} (hr : 2 ≤ r) {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    let W := WeakArrayNumber r a b
    let T := MultiTensorNumber r a b
    let M := BinarySetNumber a b
    let E := SubsetNumber RealAlphabet.{u} a b
    let L := SubsetNumber (Slot (b ^ ℵ₀)) a b
    (max W E ≤ T ∧ T ≤ min M (max W L)) ∧
      (b ^ ℵ₀ = max b (2 ^ ℵ₀) → T = max W E) := by
  let J := emptyExceptions (I:=PUnit.{u+1})
  have hi := joint_tensor_interpolation_exact J (fun _ => r) (fun _ => hr) (fun _ => ha) (fun _ => hab)
  have hW : sInf {q | JointWeakArrayCover J (fun _ => r) (fun _ => a) (fun _ => b) q} = WeakArrayNumber r a b :=
    congrArg sInf (Set.ext fun q => single_joint_cover_iff _ q)
  have hT : sInf {q | JointMultiTensorCover J (fun _ => r) (fun _ => a) (fun _ => b) q} = MultiTensorNumber r a b :=
    congrArg sInf (Set.ext fun q => single_joint_cover_iff _ q)
  have hM : JointBinarySetNumber J (fun _ => a) (fun _ => b) = BinarySetNumber a b :=
    congrArg sInf (Set.ext fun q => single_joint_cover_iff _ q)
  have hE (X : Type u) : JointSubsetNumber J (fun _ => X) (fun _ => a) (fun _ => b) = SubsetNumber X a b :=
    congrArg sInf (Set.ext fun q => single_joint_cover_iff (fun (S : SmallSubset X a) (T : SmallSubset X b) =>
      S.val ⊆ T.val) q)
  dsimp only at hi ⊢
  rw [hW,hT,hM,hE,hE] at hi
  exact ⟨hi.1,fun h => hi.2 (fun _ => h)⟩

theorem sorted_interpolation_individual (P : SortedOperationSignature.{u})
    [Countable P.sorts] [Countable P.Sym] {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hNonUnary : ∃ f : P.Sym, 2 ≤ P.arity f) :
    let m := SortedSetNumber P a b
    let t := SortedOrdinaryNumber P a b
    let ρ := SortedPureNumber P a b
    let M := BinarySetNumber a b
    let E := SubsetNumber RealAlphabet.{u} a b
    let L := SubsetNumber (Slot (b ^ ℵ₀)) a b
    (max m E ≤ t ∧ t ≤ ρ ∧ ρ ≤ min M (max m L)) ∧
      (b ^ ℵ₀ = max b (2 ^ ℵ₀) → t = max m E ∧ ρ = max m E) := by
  let J := emptyExceptions (I:=PUnit.{u+1})
  have hI := joint_sorted_interpolation_core J (fun _ => P) (fun _ => ha) (fun _ => hab) (fun _ => hNonUnary)
  have hm : JointSortedSetNumber J (fun _ => P) (fun _ => a) (fun _ => b) = SortedSetNumber P a b :=
    congrArg sInf (Set.ext fun q => single_joint_cover_iff _ q)
  have ht : JointSortedOrdinaryNumber J (fun _ => P) (fun _ => a) (fun _ => b) = SortedOrdinaryNumber P a b :=
    congrArg sInf (Set.ext fun q => single_joint_cover_iff _ q)
  have hp : JointSortedPureNumber J (fun _ => P) (fun _ => a) (fun _ => b) = SortedPureNumber P a b :=
    congrArg sInf (Set.ext fun q => single_joint_cover_iff _ q)
  have hM : JointBinarySetNumber J (fun _ => a) (fun _ => b) = BinarySetNumber a b :=
    congrArg sInf (Set.ext fun q => single_joint_cover_iff _ q)
  have hE (X : Type u) : JointSubsetNumber J (fun _ => X) (fun _ => a) (fun _ => b) = SubsetNumber X a b :=
    congrArg sInf (Set.ext fun q => single_joint_cover_iff (fun (S : SmallSubset X a) (T : SmallSubset X b) =>
      S.val ⊆ T.val) q)
  dsimp only at hI ⊢
  rw [hm,ht,hp,hM,hE,hE] at hI
  exact ⟨hI.1,fun h => hI.2 (fun _ => h)⟩

theorem tensor_interpolation_successor {r : ℕ} (hr : 2 ≤ r) {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = Order.succ b) (h : 1 < WeakArrayNumber r a b) :
    MultiTensorNumber r a b = WeakArrayNumber r a b := by
  have hL : SubsetNumber (Slot (b ^ ℵ₀)) a b ≤ Order.succ b := by
    rw [hpow]
    exact csInf_le (OrderBot.bddBelow _) (smallSubsets_successor_cover (ha.trans hab) hab)
  have hW := weak_number_succ_lower_of_not_one (by omega : 0 < r) ha hab h
  exact le_antisymm
    (((tensor_interpolation_individual hr ha hab).1.2.trans (min_le_right _ _)).trans
      (max_le le_rfl (hL.trans hW)))
    (multiTensor_weak_lower (by omega) ha hab)

#print axioms sorted_interpolation_individual
#print axioms tensor_interpolation_individual
#print axioms tensor_interpolation_successor
end
end IU.Root.Ch17.JointGroups
