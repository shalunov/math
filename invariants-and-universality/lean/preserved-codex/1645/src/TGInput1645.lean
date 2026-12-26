import JointGroupsCyclicSizeExact
import JointGroupsMultiCyclicExact
import Mathlib.Algebra.Ring.BooleanRing
import Ground1631

/-! Free elementary abelian 2-groups on the tagged input points.
The public multicyclic extension theorem applies with values in the
additive group of the Boolean ring of the forcing algebra. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.TG
open Cardinal IU1631 IU.Root.Ch17.JointGroups
open scoped Classical DirectSum
universe u
variable {B J I : Type u} {a : Cardinal.{u}}

abbrev Vector (J : Type u) := ⨁ _ : J, IntCyclic 2

def basis (j : J) : Vector J :=
  DirectSum.of (fun _ : J => IntCyclic 2) j (intCyclicOne 2)

theorem twice (j : J) : basis j + basis j = 0 := by
  have h : (2 : ℤ) • basis j = 0 := by
    unfold basis
    rw [← map_zsmul]
    exact (congrArg _ (intCyclicOne_annihilated 2)).trans (map_zero _)
  rwa [two_zsmul] at h

theorem extend [Finite I] [BooleanRing B] (A : (I → J) → B) :
    ∃ f : MultilinearMap ℤ (fun _ : I => Vector J) B,
      ∀ x, f (fun i => basis (x i)) = A x := by
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let d : (Fin (Fintype.card I) → J) → B := fun x => A (fun i => x (e i))
  have hd (j : Fin (Fintype.card I) → J) : (2 : ℤ) • d j = 0 := by
    rw [two_zsmul, BooleanRing.add_self]
  obtain ⟨f,hf⟩ := finite_multicyclic_extend (Fintype.card I) (fun _ => J)
    (fun _ _ => 2) d (fun j _ => hd j)
  let g : MultilinearMap ℤ (fun _ : Fin (Fintype.card I) => Vector J) B := f
  refine ⟨g.domDomCongr e.symm, fun x => ?_⟩
  have hh := hf (fun t => x (e.symm t))
  simp only [d, e.symm_apply_apply] at hh
  exact hh

/-- Unary extension of the singleton map separates the generators,
also from zero. This argument uses no choice of a basis for a quotient. -/
theorem basis_spec (J : Type u) :
    Function.Injective (@basis J) ∧ ∀ j : J, basis j ≠ 0 := by
  let d : (ULift.{u} (Fin 1) → J) → AsBoolRing (Set J) := fun x => toBoolRing {x ⟨0⟩}
  obtain ⟨f,hf⟩ := extend d
  have h (j : J) : ofBoolRing (f (fun _ => basis j)) = {j} :=
    congrArg ofBoolRing (hf (fun _ => j))
  constructor
  · intro i j e
    exact Set.singleton_injective ((h i).symm.trans (by rw [e, h]))
  · intro j e
    have hz := h j
    rw [e, f.map_coord_zero (⟨0⟩ : ULift.{u} (Fin 1)) rfl, ofBoolRing_zero] at hz
    exact Set.singleton_ne_empty j hz.symm

theorem vectorSize [Finite I] [Nonempty I] (ha : ℵ₀ ≤ a) :
    #(Vector (I × Color a)) = #(Color a) := by
  have ht : #(I × Color a) = a := by
    rw [mk_prod, lift_id, lift_id, mk_ord_toType]
    exact mul_eq_right ha
      ((lt_aleph0_iff_finite.mpr (inferInstance : Finite I)).le.trans ha)
      (mk_ne_zero_iff.mpr inferInstance)
  rw [mk_ord_toType]
  exact le_antisymm (cyclicSum_card_le _ ha ht.le)
    (ht.symm.trans_le (mk_le_of_injective (basis_spec (I × Color a)).1))

end IU1645.TG
end

#print axioms IU1645.TG.twice
#print axioms IU1645.TG.extend
#print axioms IU1645.TG.basis_spec
#print axioms IU1645.TG.vectorSize
