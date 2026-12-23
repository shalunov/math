module
public import JointGroupsSortedInterpolationTensorExact
public import JointGroupsNaturalTailExact
public import UniformArrayPaletteExact
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem joint_tensor_interpolation_exact {I : Type u} (J : ExceptionIdeal I) (r : I → ℕ)
    (hr : ∀ i, 2 ≤ r i) {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hab : ∀ i, a i ≤ b i) :
    let W := sInf {q | JointWeakArrayCover J r a b q}
    let T := sInf {q | JointMultiTensorCover J r a b q}
    let M := JointBinarySetNumber J a b
    let E := JointSubsetNumber J (fun _ => RealAlphabet.{u}) a b
    let L := JointSubsetNumber J (fun i => (b i ^ ℵ₀).ord.ToType) a b
    (max W E ≤ T ∧ T ≤ min M (max W L)) ∧
      ((∀ i, b i ^ ℵ₀ = max (b i) (2 ^ ℵ₀)) → T = max W E) := by
  let hR (i : I) : 0 < r i := by have := hr i; omega
  let P (i : I) := multiTensorSignature (r i) (hR i)
  have ht : sInf {q | JointMultiTensorCover J r a b q} = JointSortedOrdinaryNumber J P a b :=
    congrArg sInf (Set.ext fun q => tensor_joint_cover_iff_sorted_ordinary J r hR a b q)
  have hw : sInf {q | JointWeakArrayCover J r a b q} = JointSortedSetNumber J P a b :=
    congrArg sInf (Set.ext fun q => tensor_joint_cover_iff_weak J r hR ha hab q)
  dsimp only
  rw [ht,hw]
  obtain ⟨⟨hL,hM,hU⟩,hE⟩ := joint_sorted_interpolation_core J P ha hab (fun i => ⟨PUnit.unit,hr i⟩)
  exact ⟨⟨hL,hM.trans hU⟩,fun h => (hE h).1⟩

theorem single_joint_cover_iff {A B : Type u} (R : A → B → Prop) (q : Cardinal.{u}) :
    JointCover (emptyExceptions (I:=PUnit.{u+1})) (fun _ => R) q ↔ CofinalAt R q := by
  refine (emptyJoint_cover_iff _ _).trans ⟨?_ ,?_⟩
  · exact cofinalAt_of_coding (fun a (_ : PUnit.{u+1}) => a) (fun H => H PUnit.unit)
      (fun _ _ h => h PUnit.unit) q
  · exact cofinalAt_of_coding (fun a => a PUnit.unit) (fun B (_ : PUnit.{u+1}) => B)
      (fun a _ h i => by cases i; exact h) q

theorem smallSubsets_successor_cover {a b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hab : a ≤ b) :
    CofinalAt
      (fun (S : SmallSubset (Slot (Order.succ b)) a) (T : SmallSubset (Slot (Order.succ b)) b) => S.val ⊆ T.val)
      (Order.succ b) := by
  let c := Order.succ b
  let F (x : Slot c) : SmallSubset (Slot c) b :=
    ⟨Prefix x,(Order.lt_succ_iff.mp (prefix_card_lt (hb.trans (Order.le_succ b)) x))⟩
  refine ⟨Set.range F,Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType c),fun S => ?_⟩
  let o : Ordinal.{u} := ⨆ s : S.val, position s.val
  have hCIndex : Cardinal.mk S.val < c.ord.cof := by
    change Cardinal.mk S.val < (Order.succ b).ord.cof
    rw [(Cardinal.isRegular_succ hb).cof_ord]
    exact (S.property.trans hab).trans_lt (Order.lt_succ b)
  have hc : o < c.ord := Ordinal.iSup_lt_of_lt_cof hCIndex (fun s => position_lt s.val)
  let x : Slot c := Ordinal.ToType.mk ⟨o,hc⟩
  refine ⟨F x,⟨x,rfl⟩,fun z hz => ?_⟩
  change position z ≤ position x
  have hO : position x = o := by simp [x,position]
  rw [hO]
  exact Ordinal.le_iSup _ (⟨z,hz⟩ : S.val)

theorem weak_array_cover_one_of_small_family {r : ℕ} (hr : 0 < r) {a b q : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (hq : q ≤ b) (h : WeakArrayCover r a b q) :
    WeakArrayCover r a b 1 := by
  obtain ⟨S,hS,h⟩ := h
  by_cases hN : Nonempty S
  · let : Nonempty S := hN
    let : Nonempty (Slot b) := slot_nonempty hb
    let e := toOrdinalSlots (slot_card_pair hb (hS.trans hq) (Cardinal.mk_ord_toType b).le)
    let d := Function.invFun e
    have hd : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
    let U : Array r b (Slot b) := fun v => (d (v ⟨0,hr⟩)).1.val (fun i => (d (v i)).2)
    refine ⟨{U},(Cardinal.mk_singleton U).le,fun T => ?_⟩
    obtain ⟨H,hH,l,o,hF⟩ := h T
    let B : S := ⟨H,hH⟩
    refine ⟨U,rfl,fun i x => e (B,l i x),o,fun x => ?_⟩
    change (d (e (B,l ⟨0,hr⟩ (x ⟨0,hr⟩)))).1.val (fun i => (d (e (B,l i (x i)))).2) = _
    rw [hd]
    exact (congrArg H (funext (fun i => congrArg Prod.snd (hd (B,l i (x i)))))).trans (hF x)
  · let T : Array r a (Slot a) := fun _ => zeroSlot ha
    obtain ⟨H,hH,_⟩ := h T
    exact (hN ⟨⟨H,hH⟩⟩).elim

theorem weak_number_succ_lower_of_not_one {r : ℕ} (hr : 0 < r) {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (h : 1 < WeakArrayNumber r a b) : Order.succ b ≤ WeakArrayNumber r a b := by
  apply Order.succ_le_of_lt
  by_contra hb
  have hS : {q | WeakArrayCover r a b q}.Nonempty := weakArray_cover_nonempty ha hab
  have hT : WeakArrayCover r a b (WeakArrayNumber r a b) := csInf_mem hS
  have hOne := weak_array_cover_one_of_small_family hr ha (ha.trans hab) (le_of_not_gt hb) hT
  exact (not_le_of_gt h) (csInf_le (OrderBot.bddBelow _) hOne)

#print axioms joint_tensor_interpolation_exact
#print axioms smallSubsets_successor_cover
#print axioms weak_number_succ_lower_of_not_one
end
end IU.Root.Ch17.JointGroups
