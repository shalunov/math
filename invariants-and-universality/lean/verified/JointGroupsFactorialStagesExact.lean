module
public import JointGroupsSmallDivisibleExact
public import JointGroupsStagedEmbeddingExact
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Ring.Rat

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def integerAtom : ℤ →+ ULift.{u} RationalDivisibleAtom where
  toFun k := ⟨((k : ℚ),0)⟩
  map_zero' := by apply ULift.ext; ext <;> simp
  map_add' := by intro a b; apply ULift.ext; ext <;> simp

theorem integerAtom_injective : Function.Injective (integerAtom.{u}) := by
  intro a b h
  exact Int.cast_injective (congrArg (fun x : ULift.{u} RationalDivisibleAtom => x.down.1) h)

theorem denominator_clears (q : ℚ) : q.den • q = (q.num : ℚ) := by
  rw [nsmul_eq_mul,Rat.den_mul_eq_num]

theorem atom_clears (x : ULift.{u} RationalDivisibleAtom) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ (integerAtom.{u}).range := by
  obtain ⟨⟨q,c⟩⟩ := x
  obtain ⟨p,hp⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) c
  change (p : AddCircle (1 : ℚ)) = c at hp
  subst c
  refine ⟨p.den * q.den,Nat.mul_pos p.den_pos q.den_pos,p.den • q.num,?_⟩
  apply ULift.ext
  apply Prod.ext
  · change ((p.den • q.num : ℤ) : ℚ) = (p.den * q.den) • q
    rw [Nat.mul_comm p.den q.den,mul_nsmul,denominator_clears]
    exact (map_nsmul (Int.castAddHom ℚ) p.den q.num)
  · change 0 = (p.den * q.den) • (p : AddCircle (1 : ℚ))
    rw [mul_nsmul,← AddCircle.coe_nsmul,denominator_clears,
      show ((p.num : ℚ) : AddCircle (1:ℚ)) = 0 from
        (AddCircle.coe_eq_zero_iff (p:=(1:ℚ))).mpr ⟨p.num,by simp [zsmul_eq_mul]⟩,smul_zero]

def integerLattice (b : Cardinal.{u}) : (b.ord.ToType →₀ ℤ) →+ SmallDivisible b :=
  Finsupp.mapRange.addMonoidHom integerAtom

theorem integerLattice_injective (b : Cardinal.{u}) : Function.Injective (integerLattice b) :=
  Finsupp.mapRange_injective integerAtom (map_zero integerAtom) integerAtom_injective

theorem smallDivisible_clears {b : Cardinal.{u}} (f : SmallDivisible b) :
    ∃ n : ℕ, n.factorial • f ∈ (integerLattice b).range := by
  classical
  induction f using Finsupp.induction with
  | zero => exact ⟨0,by simp⟩
  | single_add i x g hi hx ih =>
    obtain ⟨n,hn,hx⟩ := atom_clears x
    obtain ⟨m,hm⟩ := ih
    refine ⟨max n m,?_⟩
    obtain ⟨k,hk⟩ := Nat.dvd_factorial hn (le_max_left n m)
    obtain ⟨u,hu⟩ := Nat.factorial_dvd_factorial (le_max_right n m)
    rw [nsmul_add]
    apply (integerLattice b).range.add_mem
    · obtain ⟨t,ht⟩ := hx
      have he : n • Finsupp.single i x ∈ (integerLattice b).range := by
        refine ⟨Finsupp.single i t,?_⟩
        change Finsupp.mapRange integerAtom (map_zero integerAtom) (Finsupp.single i t) =
          n • Finsupp.single i x
        rw [Finsupp.mapRange_single,ht]
        exact map_nsmul (Finsupp.singleAddHom i) n x
      rw [hk,mul_nsmul]
      exact (integerLattice b).range.nsmul_mem he k
    · rw [hu,mul_nsmul]
      exact (integerLattice b).range.nsmul_mem hm u

variable {A : Type u} [AddCommGroup A] {b : Cardinal.{u}}

def factorialStages (e : A →+ SmallDivisible b) : AdditiveStages A where
  level n := (integerLattice b).range.comap (n.factorial • e)
  mono := by
    intro m n h x hx
    change n.factorial • e x ∈ (integerLattice b).range
    change m.factorial • e x ∈ (integerLattice b).range at hx
    obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial h
    rw [hk,mul_nsmul]
    exact (integerLattice b).range.nsmul_mem hx k
  covers := fun x => smallDivisible_clears (e x)

def factorialStageProjection (e : A →+ SmallDivisible b) (n : ℕ) :
    (factorialStages e).level n →+ (b.ord.ToType →₀ ℤ) :=
  let f := integerLattice b
  let E := AddEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ H => integerLattice_injective b (congrArg Subtype.val H),f.rangeRestrict_surjective⟩
  E.symm.toAddMonoidHom.comp
    (((n.factorial • e).comp ((factorialStages e).level n).subtype).codRestrict f.range
      (fun x => x.property))

theorem factorialStageProjection_kernel {e : A →+ SmallDivisible b} (he : Function.Injective e) (n : ℕ)
    (x : (factorialStages e).level n) (hx : x ∈ (factorialStageProjection e n).ker) :
    n.factorial • x = 0 := by
  let f := integerLattice b
  let E := AddEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ H => integerLattice_injective b (congrArg Subtype.val H),f.rangeRestrict_surjective⟩
  have h : E.symm ⟨n.factorial • e x.val,x.property⟩ = 0 := AddMonoidHom.mem_ker.mp hx
  have hh := congrArg E h
  rw [E.apply_symm_apply,map_zero] at hh
  apply Subtype.ext
  apply he
  change e (n.factorial • x.val) = e 0
  rw [map_nsmul,map_zero]
  exact congrArg (fun a : (integerLattice b).range => a.val) hh

#print axioms factorialStages
#print axioms factorialStageProjection_kernel
end
end IU.Root.Ch17.JointGroups
