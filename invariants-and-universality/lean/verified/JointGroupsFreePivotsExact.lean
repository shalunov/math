module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {I : Type u} [LinearOrder I] (H : AddSubgroup (I →₀ ℤ))

def freeLatticeCut (i : I) : AddSubgroup H where
  carrier := {x | ∀ j, i < j → x.val j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy j hj => by
    change x.val j + y.val j = 0
    rw [hx j hj,hy j hj,add_zero]
  neg_mem' := fun {x} hx j hj => by
    change -(x.val j) = 0
    rw [hx j hj,neg_zero]

def freeLatticeCoeff (i : I) : freeLatticeCut H i →+ ℤ where
  toFun x := x.val.val i
  map_zero' := rfl
  map_add' _ _ := rfl

def freeLatticeGenerator (i : I) : (freeLatticeCoeff H i).range :=
  (isAddCyclic_iff_exists_zmultiples_eq_top.mp
    (AddSubgroup.isAddCyclic (freeLatticeCoeff H i).range)).choose

theorem freeLatticeGenerator_spans (i : I) (k : (freeLatticeCoeff H i).range) :
    ∃ m : ℤ, m • freeLatticeGenerator H i = k :=
  AddSubgroup.mem_zmultiples_iff.mp (by
    rw [show AddSubgroup.zmultiples (freeLatticeGenerator H i) = ⊤ from
      (isAddCyclic_iff_exists_zmultiples_eq_top.mp
        (AddSubgroup.isAddCyclic (freeLatticeCoeff H i).range)).choose_spec]
    trivial)

def freeLatticePivot (i : I) : freeLatticeCut H i :=
  (freeLatticeGenerator H i).property.choose

theorem freeLatticePivot_coord (i : I) :
    (freeLatticePivot H i).val.val i = (freeLatticeGenerator H i).val :=
  (freeLatticeGenerator H i).property.choose_spec

theorem freeLatticePivot_above (i j : I) (h : i < j) :
    (freeLatticePivot H i).val.val j = 0 := (freeLatticePivot H i).property j h

theorem freeLatticePivot_multiple {i : I} (x : freeLatticeCut H i) :
    ∃ k : ℤ, x.val.val i = k • (freeLatticePivot H i).val.val i := by
  obtain ⟨k,hk⟩ := freeLatticeGenerator_spans H i ((freeLatticeCoeff H i).rangeRestrict x)
  exact ⟨k,by rw [freeLatticePivot_coord]; exact (congrArg Subtype.val hk).symm⟩

abbrev FreePivotIndex := {i : I // (freeLatticeGenerator H i).val ≠ 0}

def freeLatticeMap : (FreePivotIndex H →₀ ℤ) →+ H :=
  Finsupp.liftAddHom (fun i : FreePivotIndex H => zmultiplesHom H (freeLatticePivot H i.val).val)

theorem freeLatticeMap_single (i : FreePivotIndex H) (k : ℤ) :
    freeLatticeMap H (Finsupp.single i k) = k • (freeLatticePivot H i.val).val :=
  Finsupp.liftAddHom_apply_single _ _ _

#print axioms freeLatticePivot_multiple
end
end IU.Root.Ch17.JointGroups
