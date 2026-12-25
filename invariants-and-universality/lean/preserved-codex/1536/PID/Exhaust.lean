import PID.Pivot
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Tactic.Choose

/-! Partial products and the stage exact sequences in §15.2 and §15.3.6. -/
namespace PIDVariant
open scoped Cardinal
noncomputable section
universe u

variable (R : Type u) [CommRing R] [IsDomain R] [Countable R]

def enumerate : ℕ → {a : R // a ≠ 0} :=
  letI : Nonempty {a : R // a ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  (exists_surjective_nat _).choose

def denominator (n : ℕ) : R := ∏ i ∈ Finset.range n, (enumerate R i).val

theorem denominator_ne (n : ℕ) : denominator R n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (enumerate R i).property

theorem denominator_dvd {m n : ℕ} (h : m ≤ n) : denominator R m ∣ denominator R n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h)

theorem dvd_denominator {a : R} (ha : a ≠ 0) : ∃ n, a ∣ denominator R n := by
  let : Nonempty {a : R // a ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  have he : Function.Surjective (enumerate R) := (exists_surjective_nat _).choose_spec
  obtain ⟨i,hi⟩ := he ⟨a,ha⟩
  refine ⟨i+1,?_⟩
  have hd := Finset.dvd_prod_of_mem (fun j => (enumerate R j).val)
    (Finset.mem_range.mpr (Nat.lt_succ_self i))
  rw [hi] at hd
  exact hd

variable {R} {A : Type u} [AddCommGroup A] [Module R A]

def stage (F : Submodule R A) (n : ℕ) : Submodule R A :=
  F.comap (denominator R n • LinearMap.id)

theorem stage_mono (F : Submodule R A) : Monotone (stage F) := by
  intro m n h x hx
  change denominator R m • x ∈ F at hx
  change denominator R n • x ∈ F
  obtain ⟨r,hr⟩ := denominator_dvd R h
  rw [hr,mul_comm,mul_smul]
  exact F.smul_mem r hx

theorem free_lattice (R A : Type u) [CommRing R] [IsDomain R] [Countable R]
    [AddCommGroup A] [Module R A] :
    ∃ (I : Type u) (F : Submodule R A), Nonempty (F ≃ₗ[R] (I →₀ R)) ∧
      ∀ x : A, ∃ n, x ∈ stage F n := by
  obtain ⟨s,hs,hm⟩ := exists_maximal_linearIndepOn R (id : A → A)
  let v : s → A := fun i => i.val
  let F := Submodule.span R (Set.range v)
  refine ⟨s,F,⟨(Module.Basis.span (show LinearIndependent R v from hs)).repr⟩,fun x => ?_⟩
  by_cases h : x ∈ s
  · exact ⟨0,F.smul_mem _ (Submodule.subset_span ⟨⟨x,h⟩,rfl⟩)⟩
  obtain ⟨a,ha,hm⟩ := hm x h
  have hx : a • x ∈ F := by
    have he : id '' s = Set.range v := by ext y; simp [v]
    rw [he] at hm
    exact hm
  obtain ⟨n,r,hr⟩ := dvd_denominator R ha
  refine ⟨n,?_⟩
  change denominator R n • x ∈ F
  rw [hr,mul_comm,mul_smul]
  exact F.smul_mem r hx

def stageProjection {I : Type u} {F : Submodule R A} (e : F ≃ₗ[R] (I →₀ R)) (n : ℕ) :
    stage F n →ₗ[R] (I →₀ R) :=
  e.toLinearMap.comp ((denominator R n • (stage F n).subtype).codRestrict F (fun x => x.property))

theorem stage_split [IsPrincipalIdealRing R] {I : Type u} {F : Submodule R A}
    (e : F ≃ₗ[R] (I →₀ R)) (n : ℕ) :
    ∃ (J : Type u) (K : Submodule R (stage F n)),
      Nonempty (stage F n ≃ₗ[R] (K × (J →₀ R))) ∧ Module.IsTorsionBy R K (denominator R n) := by
  obtain ⟨lo, hw⟩ := exists_wellFoundedLT I
  let p := stageProjection e n
  let g := freeSubmoduleOfFinsupp p.range
  let q := g.symm.toLinearMap.comp p.rangeRestrict
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id
    (g.symm.surjective.comp (LinearMap.range_eq_top.mp p.range_rangeRestrict))
  refine ⟨FreePivotIndex p.range,q.ker,
    ⟨(lequivProdOfRightSplitExact q.ker.injective_subtype (Submodule.range_subtype _) hs).symm⟩,?_⟩
  intro x
  have hq : g.symm (p.rangeRestrict x.val) = 0 := x.property
  have hp : p x.val = 0 := congrArg Subtype.val (g.symm.map_eq_zero_iff.mp hq)
  have h : e ⟨denominator R n • x.val.val,x.val.property⟩ = 0 := hp
  exact Subtype.ext (Subtype.ext (congrArg (fun y : F => y.val) (e.map_eq_zero_iff.mp h)))

#print axioms free_lattice
#print axioms stage_split
end
end PIDVariant
