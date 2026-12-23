module
public import OmittedGroupPairingExact
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.Data.Finsupp.ToDFinsupp

@[expose] public section
universe u

namespace InvariantsUniversality.OmittedGroup
open IU.Root.Ch17.JointGroups
open scoped DirectSum Cardinal Classical
noncomputable section

/-- Every finitely generated subgroup is finite (no assertion that the whole group is finite). -/
def GroupLocallyFinite (S : Type u) [Group S] : Prop :=
  ∀ F : Finset S, Finite (Subgroup.closure (F : Set S))

def primeSupportSubgroup {V : Type u} {p : ℕ} (t : PrimePair V p) (L R : Finset V) :
    Subgroup (PairingGroup t) where
  carrier := { s | s.left.support ⊆ L ∧ s.right.support ⊆ R }
  one_mem' := by
    change (0 : PrimeAxis V p).support ⊆ L ∧ (0 : PrimeAxis V p).support ⊆ R
    simp
  mul_mem' := by
    intro x y hx hy
    change _ ∧ _ at hx hy
    change (x.left + y.left).support ⊆ L ∧ (x.right + y.right).support ⊆ R
    exact ⟨DFinsupp.support_add.trans (Finset.union_subset hx.1 hy.1),
      DFinsupp.support_add.trans (Finset.union_subset hx.2 hy.2)⟩
  inv_mem' := by
    intro x hx
    change (-x.left).support ⊆ L ∧ (-x.right).support ⊆ R
    rw [DFinsupp.support_neg, DFinsupp.support_neg]
    exact hx

theorem primeSupportSubgroup_finite {V : Type u} {p : ℕ} (hp : Nat.Prime p)
    (t : PrimePair V p) (L R : Finset V) : Finite (primeSupportSubgroup t L R) := by
  let _ : Finite (IntCyclic p) := Cardinal.lt_aleph0_iff_finite.mp (by
    rw [intCyclic_card_of_pos hp.pos]
    exact Cardinal.natCast_lt_aleph0)
  let _ : Finite (ZCenter.{u} p) := Cardinal.lt_aleph0_iff_finite.mp (by
    rw [center_card hp]
    exact Cardinal.natCast_lt_aleph0)
  let f (x : primeSupportSubgroup t L R) :
      (L → IntCyclic p) × (R → IntCyclic p) × ZCenter.{u} p :=
    (fun i => x.val.left i.val, fun j => x.val.right j.val, x.val.center)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply PairingGroup.extensionality
  · apply DFinsupp.ext
    intro i
    by_cases hi : i ∈ L
    · exact congrArg (fun d : (L → IntCyclic p) × (R → IntCyclic p) × ZCenter.{u} p =>
        d.1 ⟨i, hi⟩) h
    · have hx : x.val.left.support ⊆ L := x.property.1
      have hy : y.val.left.support ⊆ L := y.property.1
      exact (DFinsupp.notMem_support_iff.mp (fun hh => hi (hx hh))).trans
        (DFinsupp.notMem_support_iff.mp (fun hh => hi (hy hh))).symm
  · apply DFinsupp.ext
    intro i
    by_cases hi : i ∈ R
    · exact congrArg (fun d : (L → IntCyclic p) × (R → IntCyclic p) × ZCenter.{u} p =>
        d.2.1 ⟨i, hi⟩) h
    · have hx : x.val.right.support ⊆ R := x.property.2
      have hy : y.val.right.support ⊆ R := y.property.2
      exact (DFinsupp.notMem_support_iff.mp (fun hh => hi (hx hh))).trans
        (DFinsupp.notMem_support_iff.mp (fun hh => hi (hy hh))).symm
  · exact congrArg (fun d : (L → IntCyclic p) × (R → IntCyclic p) × ZCenter.{u} p => d.2.2) h

theorem omitted_pair_locally_finite {V : Type u} {p : ℕ} (hp : Nat.Prime p)
    (t : PrimePair V p) : GroupLocallyFinite (PairingGroup t) := by
  intro F
  let L := F.biUnion (fun g => g.left.support)
  let R := F.biUnion (fun g => g.right.support)
  have h : Subgroup.closure (F : Set (PairingGroup t)) ≤ primeSupportSubgroup t L R := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    change x.left.support ⊆ L ∧ x.right.support ⊆ R
    exact ⟨fun i hi => Finset.mem_biUnion.mpr ⟨x, hx, hi⟩,
      fun i hi => Finset.mem_biUnion.mpr ⟨x, hx, hi⟩⟩
  let _ := primeSupportSubgroup_finite hp t L R
  exact Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

theorem primeAxis_card_of_infinite {V : Type u} [Infinite V] {p : ℕ} (hp : Nat.Prime p) :
    #(PrimeAxis V p) = #V := by
  let _ : Nontrivial (IntCyclic p) := ⟨⟨intCyclicOne p, 0,
    fun h => centerOne_ne_zero.{u} hp (ULift.ext h)⟩⟩
  change #(Π₀ _ : V, IntCyclic p) = #V
  rw [Cardinal.mk_congr (finsuppEquivDFinsupp (ι := V) (M := IntCyclic p)).symm,
    Cardinal.mk_finsupp_lift_of_infinite, Cardinal.lift_uzero,
    intCyclic_card_of_pos hp.pos, Cardinal.lift_natCast]
  exact max_eq_left (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk V))

theorem omitted_pair_card_of_infinite {V : Type u} [Infinite V] {p : ℕ} (hp : Nat.Prime p)
    (t : PrimePair V p) : #(PairingGroup t) = #V := by
  let e : PairingGroup t ≃ (PrimeAxis V p × PrimeAxis V p × ZCenter.{u} p) :=
    ⟨fun x => (x.left, x.right, x.center), fun x => ⟨x.1, x.2.1, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hV := Cardinal.aleph0_le_mk V
  have hfin : (p : Cardinal.{u}) ≤ #V := Cardinal.natCast_le_aleph0.trans hV
  rw [Cardinal.mk_congr e]
  simp only [Cardinal.mk_prod, Cardinal.lift_id, primeAxis_card_of_infinite hp, center_card hp]
  rw [Cardinal.mul_eq_left hV hfin (Nat.cast_ne_zero.mpr hp.ne_zero), Cardinal.mul_eq_self hV]

end
end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.omitted_pair_locally_finite
#print axioms InvariantsUniversality.OmittedGroup.omitted_pair_card_of_infinite
