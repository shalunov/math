module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.DirectSum.Basic

@[expose] public section
open scoped DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev IntCyclic (n : ℕ) := ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)

def intCyclicOne (n : ℕ) : IntCyclic n := (1 : ℤ)

section Cyclic
variable {D : Type u} [AddCommGroup D]

def cyclicLinear {n : ℕ} (d : D) (h : (n : ℤ) • d = 0) : IntCyclic n →+ D :=
  QuotientAddGroup.lift _ (zmultiplesHom D d) (fun k hk => by
    obtain ⟨a,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hk
    apply AddMonoidHom.mem_ker.mpr
    change (a * (n : ℤ)) • d = 0
    rw [← smul_smul,h,smul_zero])

theorem cyclicLinear_of {n : ℕ} (d : D) (h : (n : ℤ) • d = 0) (k : ℤ) :
    cyclicLinear d h (k : IntCyclic n) = k • d :=
  QuotientAddGroup.lift_mk _ _ _

theorem cyclicLinear_one {n : ℕ} (d : D) (h : (n : ℤ) • d = 0) :
    cyclicLinear d h (intCyclicOne n) = d := by
  rw [intCyclicOne,cyclicLinear_of,one_zsmul]

def clippedValue (n m : ℕ) (d : D) : D :=
  if (n : ℤ) • d = 0 ∧ (m : ℤ) • d = 0 then d else 0

theorem clippedValue_left (n m : ℕ) (d : D) : (n : ℤ) • clippedValue n m d = 0 := by
  unfold clippedValue
  split_ifs with h
  · exact h.1
  · exact smul_zero _

theorem clippedValue_right (n m : ℕ) (d : D) : (m : ℤ) • clippedValue n m d = 0 := by
  unfold clippedValue
  split_ifs with h
  · exact h.2
  · exact smul_zero _

def cyclicPair (n m : ℕ) (d : D) : IntCyclic n →+ IntCyclic m →+ D :=
  cyclicLinear (cyclicLinear (clippedValue n m d) (clippedValue_right n m d)) (by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨k,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (m : ℤ)) x
    change (n : ℤ) • cyclicLinear (clippedValue n m d) (clippedValue_right n m d) (k : IntCyclic m) = 0
    rw [cyclicLinear_of,smul_smul,mul_comm,← smul_smul,clippedValue_left,smul_zero])

theorem cyclicPair_one (n m : ℕ) (d : D) :
    cyclicPair n m d (intCyclicOne n) (intCyclicOne m) = clippedValue n m d := by
  rw [cyclicPair,cyclicLinear_one,cyclicLinear_one]

theorem intCyclicOne_annihilated (n : ℕ) : (n : ℤ) • intCyclicOne n = 0 := by
  change (n : ℤ) • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (n : ℤ)) 1) = 0
  rw [← map_zsmul,zsmul_eq_mul,mul_one]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
end Cyclic

def formsOnCyclicSums {I J : Type u} [DecidableEq I] [DecidableEq J] {D : Type u} [AddCommGroup D]
    (n : I → ℕ) (m : J → ℕ) (v : I → J → D) :
    (⨁ i, IntCyclic (n i)) →+ (⨁ j, IntCyclic (m j)) →+ D :=
  DirectSum.toAddMonoid (fun i =>
    { toFun := fun x => DirectSum.toAddMonoid (fun j => cyclicPair (n i) (m j) (v i j) x)
      map_zero' := DirectSum.addHom_ext (fun j y => by
        rw [DirectSum.toAddMonoid_of,map_zero]
        rfl)
      map_add' := fun x y => DirectSum.addHom_ext (fun j z => by
        rw [DirectSum.toAddMonoid_of,map_add]
        change (cyclicPair (n i) (m j) (v i j) x) z + (cyclicPair (n i) (m j) (v i j) y) z =
          (DirectSum.toAddMonoid (fun k => cyclicPair (n i) (m k) (v i k) x) (DirectSum.of _ j z)) +
          (DirectSum.toAddMonoid (fun k => cyclicPair (n i) (m k) (v i k) y) (DirectSum.of _ j z))
        rw [DirectSum.toAddMonoid_of,DirectSum.toAddMonoid_of]) })

theorem formsOnCyclicSums_generator {I J : Type u} [DecidableEq I] [DecidableEq J] {D : Type u} [AddCommGroup D]
    (n : I → ℕ) (m : J → ℕ) (v : I → J → D) (i : I) (j : J) :
    formsOnCyclicSums n m v (DirectSum.of _ i (intCyclicOne (n i)))
      (DirectSum.of _ j (intCyclicOne (m j))) = clippedValue (n i) (m j) (v i j) := by
  unfold formsOnCyclicSums
  rw [DirectSum.toAddMonoid_of]
  change DirectSum.toAddMonoid (fun k => cyclicPair (n i) (m k) (v i k) (intCyclicOne (n i)))
    (DirectSum.of _ j (intCyclicOne (m j))) = _
  rw [DirectSum.toAddMonoid_of,cyclicPair_one]

theorem intCyclicCoe_as_zsmul {n : ℕ} (k : ℤ) :
    (k : IntCyclic n) = k • intCyclicOne n := by
  change QuotientAddGroup.mk' _ k = k • QuotientAddGroup.mk' _ 1
  rw [← map_zsmul,zsmul_eq_mul,mul_one]
  rfl

theorem cyclicHom_ext {n : ℕ} {D : Type u} [AddCommGroup D]
    {f g : IntCyclic n →+ D} (h : f (intCyclicOne n) = g (intCyclicOne n)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨k,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (n : ℤ)) x
  change f (k : IntCyclic n) = g (k : IntCyclic n)
  rw [intCyclicCoe_as_zsmul,map_zsmul,map_zsmul,h]

theorem cyclicSum_hom_ext {I D : Type u} [DecidableEq I] [AddCommGroup D] (n : I → ℕ)
    {f g : (⨁ i, IntCyclic (n i)) →+ D}
    (h : ∀ i, f (DirectSum.of _ i (intCyclicOne (n i))) = g (DirectSum.of _ i (intCyclicOne (n i)))) :
    f = g := by
  apply DirectSum.addHom_ext
  intro i x
  let a := DirectSum.of (fun i : I => IntCyclic (n i)) i
  have H : f.comp a = g.comp a := cyclicHom_ext (h i)
  exact DFunLike.congr_fun H x

theorem cyclicSums_form_ext {I J D : Type u} [DecidableEq I] [DecidableEq J] [AddCommGroup D] (n : I → ℕ) (m : J → ℕ)
    {f g : (⨁ i, IntCyclic (n i)) →+ (⨁ j, IntCyclic (m j)) →+ D}
    (h : ∀ i j, f (DirectSum.of _ i (intCyclicOne (n i))) (DirectSum.of _ j (intCyclicOne (m j))) =
      g (DirectSum.of _ i (intCyclicOne (n i))) (DirectSum.of _ j (intCyclicOne (m j)))) : f = g := by
  apply cyclicSum_hom_ext n
  intro i
  exact cyclicSum_hom_ext m (h i)

#print axioms cyclicSums_form_ext
#print axioms formsOnCyclicSums_generator
end
end IU.Root.Ch17.JointGroups
