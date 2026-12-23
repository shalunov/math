module
public import LevelDivisionTorsionExact
public import JointGroupsMultiCyclicExact
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Data.Finsupp.ToDFinsupp

@[expose] public section
universe u v

namespace InvariantsUniversality.LevelDivision
open IU.Root.Ch17.JointGroups
open scoped DirectSum BigOperators Classical
noncomputable section

abbrev ResidueMultilinear (X : Type u) (r m : ℕ) (C : Type v) [AddCommGroup C] :=
  MultilinearMap ℤ (fun _ : Fin r => Residues X m) C

def stageUnit {X : Type u} (m : ℕ) (x : X) : Residues X m := Finsupp.single x 1

@[simp] theorem reduceResidues_stageUnit {X : Type u} {m n : ℕ}
    (h : m ∣ n) (x : X) : reduceResidues X h (stageUnit n x) = stageUnit m x := by
  rw [reduceResidues, stageUnit, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
  change Finsupp.single x ((ZMod.castHom h (ZMod m)) 1) = Finsupp.single x 1
  rw [map_one]

def residueCyclicEquiv (X : Type u) (m : ℕ) :
    Residues X m ≃+ (⨁ _ : X, IntCyclic m) :=
  (Finsupp.mapRange.addEquiv (Int.quotientZMultiplesNatEquivZMod m).symm).trans finsuppAddEquivDFinsupp

theorem residueCyclicEquiv_unit {X : Type u} (m : ℕ) (x : X) :
    residueCyclicEquiv X m (stageUnit m x) =
      DirectSum.of (fun _ : X => IntCyclic m) x (intCyclicOne m) := by
  have hc : (Int.quotientZMultiplesNatEquivZMod m).symm 1 = intCyclicOne m := by
    apply (Int.quotientZMultiplesNatEquivZMod m).injective
    rw [AddEquiv.apply_symm_apply]
    unfold Int.quotientZMultiplesNatEquivZMod intCyclicOne
    rw [AddEquiv.trans_apply]
    let e := QuotientAddGroup.quotientAddEquivOfEq (ZMod.ker_intCastAddHom m)
    have he : e (↑(1 : ℤ)) = ↑(1 : ℤ) :=
      QuotientAddGroup.quotientAddEquivOfEq_mk (ZMod.ker_intCastAddHom m) 1
    have hs := congrArg e.symm he
    rw [e.symm_apply_apply] at hs
    rw [← hs]
    have ha := QuotientAddGroup.quotientKerEquivOfRightInverse_apply (Int.castAddHom (ZMod m))
      (fun z => (z.cast : ℤ)) (fun z => ZMod.intCast_zmod_cast z)
      ((1 : ℤ) : ℤ ⧸ (Int.castAddHom (ZMod m)).ker)
    exact (ha.trans ((QuotientAddGroup.kerLift_mk (Int.castAddHom (ZMod m)) 1).trans
      (Int.cast_one : ((1 : ℤ) : ZMod m) = 1))).symm
  apply (finsuppAddEquivDFinsupp (ι := X) (M := IntCyclic m)).symm.injective
  unfold residueCyclicEquiv
  rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply, finsuppAddEquivDFinsupp_symm_apply]
  change (Finsupp.mapRange.addEquiv (Int.quotientZMultiplesNatEquivZMod m).symm)
    (Finsupp.single x 1) = (DFinsupp.single x (intCyclicOne m)).toFinsupp
  rw [Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_single, DFinsupp.toFinsupp_single, hc]

theorem basis_values_extend_on_residues {X C : Type u} [AddCommGroup C] {r m : ℕ}
    (v : (Fin r → X) → C) (hv : ∀ p, m • v p = 0) :
    ∃ f : ResidueMultilinear X r m C, ∀ p, f (fun i => stageUnit m (p i)) = v p := by
  obtain ⟨f, h⟩ := finite_multicyclic_extend r (fun _ => X) (fun _ _ => m) v
    (fun j _ => by rw [natCast_zsmul, hv])
  refine ⟨f.compLinearMap (fun _ => (residueCyclicEquiv X m).toIntLinearEquiv.toLinearMap), ?_⟩
  intro p
  change f (fun i => residueCyclicEquiv X m (stageUnit m (p i))) = v p
  simp_rw [residueCyclicEquiv_unit]
  exact h p

theorem residueMultilinear_sum_formula {X : Type u} {C : Type v} [AddCommGroup C] {m r : ℕ}
    (hm : 0 < m) (f : ResidueMultilinear X r m C) (a : Fin r → Residues X m) :
    f a = ∑ p ∈ Fintype.piFinset (fun i => (a i).support),
      (∏ i, ((a i (p i)).val : ℤ)) • f (fun i => stageUnit m (p i)) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  have hA : (fun i => ∑ j ∈ (a i).support, Finsupp.single j (a i j)) = a :=
    funext (fun i => Finsupp.sum_single (a i))
  calc
    f a = f (fun i => ∑ j ∈ (a i).support, Finsupp.single j (a i j)) := congrArg f hA.symm
    _ = ∑ p ∈ Fintype.piFinset (fun i => (a i).support),
        f (fun i => Finsupp.single (p i) (a i (p i))) :=
      f.map_sum_finset (fun i j => Finsupp.single j (a i j)) (fun i => (a i).support)
    _ = _ := Finset.sum_congr rfl (fun p _ => by
      have halg (i : Fin r) :
          Finsupp.single (p i) (a i (p i)) = ((a i (p i)).val : ℤ) • stageUnit m (p i) := by
        ext x
        by_cases he : x = p i
        · subst x
          rw [Finsupp.single_eq_same, Finsupp.smul_apply, stageUnit, Finsupp.single_eq_same,
            zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
        · simp [stageUnit, Finsupp.single_eq_of_ne he]
      simp_rw [halg]
      exact f.map_smul_univ _ _)

theorem residueMultilinear_ext_on_basis {X : Type u} {C : Type v} [AddCommGroup C] {m r : ℕ}
    (hm : 0 < m) (f g : ResidueMultilinear X r m C)
    (h : ∀ p : Fin r → X, f (fun i => stageUnit m (p i)) = g (fun i => stageUnit m (p i))) :
    f = g := by
  apply MultilinearMap.ext
  intro a
  rw [residueMultilinear_sum_formula hm f, residueMultilinear_sum_formula hm g]
  simp_rw [h]

end
end InvariantsUniversality.LevelDivision

#print axioms InvariantsUniversality.LevelDivision.basis_values_extend_on_residues
#print axioms InvariantsUniversality.LevelDivision.residueMultilinear_sum_formula
