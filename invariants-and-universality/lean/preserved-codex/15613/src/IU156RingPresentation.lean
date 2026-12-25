module
public import IU156BoundedTable

/-! The presentation on printed p. 298. Reduction of a coefficient modulo
h_i leaves a coordinate in the direct sum. To record the carry z_i, realize
the relation h_i e_i = z_i in the ambient divisible group and record the
residue of its root modulo the annihilator D. -/
@[expose] public section
open scoped Cardinal DirectSum Classical
open IU.Root.Packing
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Integral.Bounded
open SemigroupTests (Label)
noncomputable section
variable {c : Cardinal.{u}} {E : Theory}

abbrev rest (c : Cardinal.{u}) (E : Theory) := QuotientAddGroup.mk' (D c E)

/-- The residue of a solution to h u = z is independent of the solution
since h divides m. -/
theorem rest_eq {x y : SmallDivisible c} {h : ℤ} (hd : h ∣ (modulus E : ℤ))
    (he : h • x = h • y) : rest c E x = rest c E y := by
  rw [← sub_eq_zero,← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [mem_killedBy,← natCast_zsmul]
  obtain ⟨k,hk⟩ := hd
  rw [hk,mul_comm,← smul_smul,smul_sub,he,sub_self,smul_zero]

def root (i : Letter c E) : SmallDivisible c := DivisibleBy.div i.z.val (i.h : ℤ)

theorem root_relation (hm : 0 < modulus E) (i : Letter c E) :
    (i.h : ℤ) • root i = i.z.val := by
  have h0 : (i.h : ℤ) ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast hm.ne') i.hd
  exact DivisibleBy.div_cancel _ h0

theorem root_mod (hm : 0 < modulus E) (i : Letter c E) :
    (i.h : ℤ) • rest c E (root i) = 0 := by
  rw [← map_zsmul,root_relation hm]
  exact (QuotientAddGroup.eq_zero_iff _).mpr i.z.property

variable (hm : 0 < modulus E)

def residue (hm : 0 < modulus E) : U c E →+ SmallDivisible c ⧸ D c E :=
  DirectSum.toAddMonoid (fun i => cyclicLinear (rest c E (root i)) (root_mod hm i))

theorem residue_basis (hm : 0 < modulus E) (i : Letter c E) : residue hm (basis i) = rest c E (root i) := by
  rw [residue,basis,gen,DirectSum.toAddMonoid_of,cyclicLinear_one]

def presentation (hm : 0 < modulus E) (c : Cardinal.{u}) : AddSubgroup (U c E × SmallDivisible c) where
  carrier := {x | residue hm x.1 = rest c E x.2}
  zero_mem' := (map_zero _).trans (map_zero _).symm
  add_mem' := fun {x y} hx hy =>
    (map_add (residue hm) x.1 y.1).trans ((congrArg₂ (· + ·) hx hy).trans
      (map_add (rest c E) x.2 y.2).symm)
  neg_mem' := fun {x} hx =>
    (map_neg (residue hm) x.1).trans ((congrArg Neg.neg hx).trans (map_neg (rest c E) x.2).symm)

def inc : D c E →+ presentation hm c where
  toFun d := ⟨(0,d.val),(map_zero _).trans ((QuotientAddGroup.eq_zero_iff _).mpr d.property).symm⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def proj : presentation hm c →+ U c E := (AddMonoidHom.fst _ _).comp (presentation hm c).subtype

def letterLift (i : Letter c E) : presentation hm c :=
  ⟨(basis i, root i),residue_basis hm i⟩

theorem relations (i : Letter c E) : (i.h : ℤ) • letterLift hm i = inc hm i.z :=
  Subtype.ext (Prod.ext (gen_killed Letter.h i) (root_relation hm i))

theorem presentation_exact :
    Function.Injective (inc hm (c := c)) ∧ Function.Surjective (proj hm (c := c)) ∧
      (proj hm (c := c)).ker = (inc hm).range := by
  refine ⟨fun d d' h => Subtype.ext (congrArg (fun a : presentation hm c => a.val.2) h),?_,?_⟩
  · intro x
    obtain ⟨u,hu⟩ := QuotientAddGroup.mk'_surjective (D c E) (residue hm x)
    exact ⟨⟨(x,u),hu.symm⟩,rfl⟩
  · ext x
    constructor
    · intro hx
      have hz : x.val.1 = 0 := hx
      have h : rest c E x.val.2 = 0 := x.property.symm.trans
        ((congrArg (residue hm) hz).trans (map_zero _))
      exact ⟨⟨x.val.2,(QuotientAddGroup.eq_zero_iff _).mp h⟩,Subtype.ext (Prod.ext hz.symm rfl)⟩
    · rintro ⟨d,rfl⟩
      rfl

theorem size (hc : ℵ₀ ≤ c) : Cardinal.mk (presentation hm c) ≤ c :=
  (Cardinal.mk_subtype_le _).trans (slot_card_pair hc (U_card hc) (smallDivisible_card hc).le)


/-- The products are in D, and the projection kills D. -/
@[instance_reducible] def ring (r : Label c → Label c → D c E) : NonUnitalRing (presentation hm c) where
  mul x y := inc hm (F r (proj hm x) (proj hm y))
  zero_mul y := by
    change inc hm (F r 0 (proj hm y)) = 0
    rw [map_zero,AddMonoidHom.zero_apply,map_zero]
  mul_zero x := by
    change inc hm (F r (proj hm x) 0) = 0
    rw [map_zero,map_zero]
  left_distrib x y z := by
    change inc hm (F r (proj hm x) (proj hm (y+z))) = _
    rw [map_add,map_add,map_add]
    rfl
  right_distrib x y z := by
    change inc hm (F r (proj hm (x+y)) (proj hm z)) = _
    rw [map_add,map_add,AddMonoidHom.add_apply,map_add]
    rfl
  mul_assoc x y z := by
    change inc hm (F r 0 (proj hm z)) = inc hm (F r (proj hm x) 0)
    simp only [map_zero,AddMonoidHom.zero_apply]


/-- A unary equation gives equality of two additive maps. On D both are
zero. On each generator it is exactly the recorded equation. -/
theorem unary_relation (r : Label c → Label c → D c E) (p : ℤ × ℤ)
    (hp : p ∈ unary E) (x : presentation hm c) :
    p.1 • x = inc hm (diagonal r p hp (proj hm x)) := by
  have hd (d : D c E) : p.1 • d = 0 := by
    obtain ⟨k,hk⟩ := modulus_dvd hp
    rw [hk,mul_comm,← smul_smul,natCast_zsmul,
      show modulus E • d = 0 from Subtype.ext (mem_killedBy.mp d.property),smul_zero]
  let a : presentation hm c →+ presentation hm c := p.1 • AddMonoidHom.id _
  have ha (y : presentation hm c) : a y = p.1 • y := rfl
  have hk : (proj hm (c := c)).ker ≤ a.ker := by
    rw [(presentation_exact hm).2.2]
    rintro _ ⟨d,rfl⟩
    exact AddMonoidHom.mem_ker.mpr (by rw [ha,← map_zsmul,hd,map_zero])
  have hq := (presentation_exact (c := c) hm).2.1
  obtain ⟨l,hl⟩ := hq.hasRightInverse
  let u : U c E →+ presentation hm c := (proj hm).liftOfRightInverseAux l hl a hk
  have hu (y : presentation hm c) : u (proj hm y) = p.1 • y :=
    (proj hm).liftOfRightInverseAux_comp_apply l hl a hk y
  have he : u = (inc hm).comp (diagonal r p hp) := by
    apply cyclicSum_hom_ext Letter.h
    intro i
    change u (proj hm (letterLift hm i)) = inc hm (p.2 • F r (basis i) (basis i))
    rw [hu,F_diag,← i.unary p hp,map_zsmul,← relations hm i,smul_smul,
      Int.ediv_mul_cancel (i.hd.trans (modulus_dvd hp))]
  rw [← hu x, he]
  rfl

theorem ring_models (r : Label c → Label c → D c E) : letI := ring hm r
    RingModels E (presentation hm c) := by
  let := ring hm r
  have h3 (x y z : presentation hm c) : x * y * z = 0 := by
    change inc hm (F r 0 (proj hm z)) = 0
    rw [map_zero,AddMonoidHom.zero_apply,map_zero]
  apply (integral_tests h3).mpr
  constructor
  · intro p hp x
    rw [unary_relation hm r p hp x]
    exact map_zsmul (inc hm) p.2 _
  · intro p hp x y
    change p.1 • inc hm (F r (proj hm x) (proj hm y)) +
      p.2 • inc hm (F r (proj hm y) (proj hm x)) = 0
    rw [← map_zsmul (inc hm),← map_zsmul (inc hm),← map_add,F_pair r p hp,map_zero]

#print axioms presentation_exact
#print axioms relations
#print axioms ring_models
end
end IU.Root.Ch17.JointGroups.Boundary.Integral.Bounded
