module
public import JointGroupsCyclicFormExact
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section
open scoped Cardinal DirectSum
universe u v w
namespace IU.Root.Ch17.JointGroups
noncomputable section

def independentSumIso {A : Type u} [AddCommGroup A] {S : Set (Submodule ℤ A)}
    (h : sSupIndep S) : (⨁ i : S, i.val.toAddSubgroup) ≃+ (sSup S).toAddSubgroup := by
  classical
  let F (i : S) : AddSubgroup A := i.val.toAddSubgroup
  have hi : iSupIndep F := (iSupIndep_map_orderIso_iff
    (AddSubgroup.toIntSubmodule : AddSubgroup A ≃o Submodule ℤ A)).mp ((sSupIndep_iff S).mp h)
  let P : (⨁ i : S, F i) →+ A := DFinsupp.sumAddHom (fun i => (F i).subtype)
  have hr : P.range = (sSup S).toAddSubgroup := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      induction v using DirectSum.induction_on with
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | of i x =>
        change (DFinsupp.sumAddHom (fun i => (F i).subtype) (DFinsupp.single i x)) ∈ _
        rw [DFinsupp.sumAddHom_single]
        exact le_sSup i.property x.property
      | add x y hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    · change sSup S ≤ AddSubgroup.toIntSubmodule P.range
      refine sSup_le (fun i hi x hx => ?_)
      exact ⟨DFinsupp.single ⟨i,hi⟩ (⟨x,hx⟩ : F ⟨i,hi⟩),DFinsupp.sumAddHom_single _ _ _⟩
  let E := AddEquiv.ofBijective P.rangeRestrict
    ⟨fun _ _ e => hi.dfinsuppSumAddHom_injective (congrArg Subtype.val e),P.rangeRestrict_surjective⟩
  exact E.trans (AddEquiv.addSubgroupCongr hr)

def cyclicSubgroupEquiv {A : Type u} [AddCommGroup A] (x : A) :
    IntCyclic (addOrderOf x) ≃+ AddSubgroup.zmultiples x :=
  let f := zmultiplesHom A x
  let e := f.rangeRestrict
  let h : AddSubgroup.zmultiples ((addOrderOf x : ℕ) : ℤ) = e.ker :=
    (zmultiplesHom_ker_eq x).symm.trans f.ker_rangeRestrict.symm
  (QuotientAddGroup.liftEquiv _ f.rangeRestrict_surjective h).trans
    (AddEquiv.addSubgroupCongr (show f.range = AddSubgroup.zmultiples x from rfl))

def directSumComponentEquiv {I : Type u} {A : I → Type v} {B : I → Type w}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] (f : ∀ i, A i ≃+ B i) :
    (⨁ i, A i) ≃+ ⨁ i, B i := by
  classical
  let g (i : I) := (f i).toAddMonoidHom
  exact AddEquiv.ofBijective (DirectSum.map g)
    ⟨(DirectSum.map_injective g).mpr (fun i => (f i).injective),
      (DirectSum.map_surjective g).mpr (fun i => (f i).surjective)⟩

def cyclicSumSubmoduleEquiv {A : Type u} [AddCommGroup A] {S : Set (Submodule ℤ A)}
    (hS : sSupIndep S) (x : S → A) (hx : ∀ i, AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples (x i)) = i.val)
    (n : S → ℕ) (hn : ∀ i, addOrderOf (x i) = n i) :
    (⨁ i, IntCyclic (n i)) ≃+ (sSup S).toAddSubgroup := by
  let f (i : S) : IntCyclic (n i) ≃+ i.val.toAddSubgroup := by
    rw [← hn i]
    exact (cyclicSubgroupEquiv (x i)).trans (AddEquiv.addSubgroupCongr (congrArg Submodule.toAddSubgroup (hx i)))
  exact (directSumComponentEquiv f).trans (independentSumIso hS)

#print axioms independentSumIso
end
end IU.Root.Ch17.JointGroups
