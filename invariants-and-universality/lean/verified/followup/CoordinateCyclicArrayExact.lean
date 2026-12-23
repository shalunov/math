module
public import CoordinateModuloExact
public import JointGroupsCyclicFormExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.Coordinates
open scoped BigOperators Classical DirectSum
open IU.Root.Ch17.JointGroups
noncomputable section

abbrev CyclicSum {I : Type u} (n : I → ℕ) := ⨁ i, IntCyclic (n i)

def cyclicGenerator {I : Type u} (n : I → ℕ) (i : I) : CyclicSum n :=
  DirectSum.of (fun j => IntCyclic (n j)) i (intCyclicOne (n i))

def cyclicPack {I : Type u} (n : I → ℕ) : (I →₀ ℤ) →+ CyclicSum n :=
  assemble (cyclicGenerator n)

theorem cyclicPack_apply {I : Type u} (n : I → ℕ) (c : I →₀ ℤ) (i : I) :
    cyclicPack n c i = (c i : IntCyclic (n i)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [map_zero, DirectSum.zero_apply]
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, ha, hb, Finsupp.add_apply, ← QuotientAddGroup.mk_add]
  | single j a =>
    change assemble (cyclicGenerator n) (Finsupp.single j a) i = _
    rw [assemble_single]
    change a • cyclicGenerator n j i = _
    by_cases e : i = j
    · subst j
      rw [cyclicGenerator, DirectSum.of_eq_same, Finsupp.single_eq_same, intCyclicCoe_as_zsmul]
    · rw [cyclicGenerator, DirectSum.of_eq_of_ne _ _ _ e, Finsupp.single_eq_of_ne e, smul_zero]
      rfl

theorem cyclicPack_surjective {I : Type u} (n : I → ℕ) : Function.Surjective (cyclicPack n) := by
  intro c
  have h (i : I) (z : IntCyclic (n i)) : ∃ a : ℤ, (a : IntCyclic (n i)) = z :=
    QuotientAddGroup.mk_surjective z
  let select (i : I) (z : IntCyclic (n i)) : ℤ := if z = 0 then 0 else (h i z).choose
  have hzero (i : I) : select i 0 = 0 := by simp [select]
  let b := finsuppAddEquivDFinsupp.symm (c.mapRange select hzero)
  refine ⟨b, ?_⟩
  apply DFinsupp.ext
  intro i
  rw [cyclicPack_apply]
  change ((select i (c i) : ℤ) : IntCyclic (n i)) = c i
  unfold select
  split
  · rename_i e
    exact e.symm
  · exact (h i (c i)).choose_spec

theorem cyclicCoeff_killed {n : ℕ} (x : IntCyclic n) : n • x = 0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [intCyclicCoe_as_zsmul, smul_comm, ← natCast_zsmul, intCyclicOne_annihilated, smul_zero]

theorem cyclicSum_nsmul_apply {I : Type u} (n : I → ℕ) (m : ℕ) (a : CyclicSum n) (i : I) :
    (m • a) i = m • a i :=
  DFinsupp.nsmul_apply m a i

theorem cyclicSum_torsion {I : Type u} (n : I → ℕ) (hn : ∀ i, 0 < n i) (x : CyclicSum n) :
    ∃ d : ℕ, 0 < d ∧ d • x = 0 := by
  let d := ∏ i ∈ x.support, n i
  refine ⟨d,Finset.prod_pos (fun i _ => hn i), ?_⟩
  apply DFinsupp.ext
  intro i
  rw [cyclicSum_nsmul_apply, DFinsupp.zero_apply]
  by_cases hi : i ∈ x.support
  · obtain ⟨k,h⟩ := Finset.dvd_prod_of_mem n hi
    change (∏ j ∈ x.support, n j) • x i = 0
    rw [h, Nat.mul_comm, mul_smul, cyclicCoeff_killed, nsmul_zero]
  · rw [DFinsupp.notMem_support_iff.mp hi, nsmul_zero]

def cyclicAssemble {I A : Type*} [AddCommGroup A] {n : I → ℕ} (v : I → A)
    (hv : ∀ i, n i • v i = 0) : CyclicSum n →+ A :=
  DirectSum.toAddMonoid (fun i => cyclicLinear (v i) (by rw [natCast_zsmul, hv]))

theorem cyclicAssemble_generator {I A : Type*} [AddCommGroup A] {n : I → ℕ} (v : I → A)
    (hv : ∀ i, n i • v i = 0) (i : I) :
    cyclicAssemble v hv (cyclicGenerator n i) = v i := by
  rw [cyclicAssemble, cyclicGenerator, DirectSum.toAddMonoid_of, cyclicLinear_one]

theorem cyclicAssemble_pack {I A : Type*} [AddCommGroup A] {n : I → ℕ} (v : I → A)
    (hv : ∀ i, n i • v i = 0) (c : I →₀ ℤ) :
    cyclicAssemble v hv (cyclicPack n c) = assemble v c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single i z =>
    change cyclicAssemble v hv (assemble (cyclicGenerator n) (Finsupp.single i z)) = _
    rw [assemble_single, map_zsmul, cyclicAssemble_generator, assemble_single]

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.cyclicPack_surjective
#print axioms InvariantsUniversality.Coordinates.cyclicSum_torsion
