import Names1639

/-! §16.3.9. Name counts over the preparation, before adding κ⁺ reals.
The universal quantification is over actual W-names. No claim that two
different names must be forced to be different is needed for the upper
bound. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU1631 EastonBV EastonBV.Name
namespace IU1639
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] [Nontrivial B]

theorem enumerate_subsets {X : Type u} {θ : Cardinal.{u}} (h : #(X → B) ≤ θ) :
    ∃ F : Slot θ → Name B,
      (∀ j, sub (F j) (check (roster X)) = ⊤) ∧
      ∀ (p : B) (A : Name B), p ≤ sub A (check (roster X)) → ∃ j, p ≤ beq A (F j) := by
  let e := IU.Root.Ch17.JointGroups.toOrdinalSlots h
  refine ⟨fun j => asSet (Function.invFun e j),fun j => ?_,fun p A ha => ?_⟩
  · apply top_unique
    change ⊤ ≤ ⨅ x : X, (Function.invFun e j) x ⇨
      mem (check (IU1632.Raw.label x)) (check (roster X))
    refine le_iInf fun x => le_himp_iff.mpr ?_
    exact le_top.trans (entry_mem (check (roster X) : Name B) x)
  · refine ⟨e (coeff X A),?_⟩
    dsimp only
    rw [Function.leftInverse_invFun e.injective]
    exact asSet_at ha

omit [CompleteBooleanAlgebra B] in
theorem larger_subsets {δ : Cardinal.{u}} (hB : #B ≤ ℵ_ 3)
    (hδ : ℵ₀ ≤ δ) (hp : (2 : Cardinal.{u}) ^ δ = ℵ_ 4) :
    #(Slot δ → B) = ℵ_ 4 := by
  rw [mk_arrow,lift_id,lift_id,mk_ord_toType]
  have hlo : 2 ≤ #B := Cardinal.two_le_iff_one_lt.mpr
    (Cardinal.one_lt_iff_nontrivial.mpr inferInstance)
  have h34 : (ℵ_ 3 : Cardinal.{u}) ≤ ℵ_ 4 :=
    (Order.le_succ _).trans_eq succ_three
  exact le_antisymm ((power_le_power_right (hB.trans h34)).trans_eq (theta_power hδ hp))
    (hp.symm.trans_le (power_le_power_right hlo))

theorem name_counts (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
    (hd : DensityLE B (ℵ_ 3)) (hc : CCC B) :
    #(NatKey.{u} → B) ≤ ℵ_ 3 ∧ #(Slot (ℵ₁ : Cardinal.{u}) → B) = ℵ_ 4 ∧ #(Slot (ℵ_ 2 : Cardinal.{u}) → B) = ℵ_ 4 ∧
    ∀ μ : Cardinal.{u}, ℵ_ 3 ≤ μ → (cardinalCollapseTruth μ : B) = ⊥ := by
  have hp3 := (preparation_counts ch hq).2.1
  have ht := (((exactTransfer _ (second_regular.1.trans second_lt_third.le)).1 B).2.2 hd).2 hc hp3
  refine ⟨?_,larger_subsets ht.size aleph0_lt_aleph_one.le hp,
    larger_subsets ht.size second_regular.1 hq,ht.cardinals⟩
  have hN : #(NatKey.{u}) = ℵ₀ := by simp [NatKey]
  rw [mk_arrow,lift_id,lift_id,hN]
  exact (power_le_power_right ht.size).trans_eq hp3
end IU1639
