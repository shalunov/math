module
public import JointGroupsSmallDerivedExact

@[expose] public section
open scoped Cardinal commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def BoundedGroup.isDerivedBounded {b : Cardinal.{u}} (G : BoundedGroup b) (n : ℕ) : Prop :=
  letI := G.group
  ClassTwo G.verts ∧ ExponentDivides n (commutator G.verts)

def BoundedGroup.isExponentBounded {b : Cardinal.{u}} (G : BoundedGroup b) (e : ℕ) : Prop :=
  letI := G.group
  ClassTwo G.verts ∧ ExponentDivides e G.verts

abbrev DerivedBoundedCode (b : Cardinal.{u}) (n : ℕ) := {G : BoundedGroup b // G.isDerivedBounded n}
abbrev ExponentBoundedCode (b : Cardinal.{u}) (e : ℕ) := {G : BoundedGroup b // G.isExponentBounded e}

theorem centerQuotient_exponent_of_derived {G : Type u} [Group G] {n : ℕ}
    (hc : ClassTwo G) (hD : ExponentDivides n (commutator G)) :
    ExponentDivides n (CenterQuotient G) := by
  intro z
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) z
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← (hc g x g).commutatorElement_pow_right]
  exact congrArg Subtype.val (hD (commutatorUnit x g))

theorem classTwo_mul_pow {G : Type u} [Group G] (hc : ClassTwo G) (x y : G) (n : ℕ) :
    (x*y)^n = x^n * y^n * ⁅y,x⁆ ^ n.choose 2 := by
  let c := ⁅y,x⁆
  have cent (k : ℕ) (z : G) : Commute (c^k) z := ((hc z y x).symm).pow_left k
  have swap (m : ℕ) : y^m*x = c^m*(x*y^m) := by
    rw [(hc y y x).commutatorElement_pow_left,commutatorElement_def]
    simp [mul_assoc]
  change (x*y)^n = x^n*y^n*c^n.choose 2
  induction n with
  | zero => simp
  | succ m ih =>
    have hs : y^m*x*y = (x*y^(m+1))*c^m := by
      rw [swap,pow_succ,mul_assoc (c^m),← mul_assoc x]
      exact (cent m (x * y^m * y)).eq
    calc
      (x*y)^(m+1) = (x^m*y^m*c^m.choose 2)*(x*y) := by rw [pow_succ,ih]
      _ = (x^m*((y^m*x)*y))*c^m.choose 2 := by
        rw [mul_assoc (x^m*y^m), (cent (m.choose 2) (x*y)).eq]
        simp only [mul_assoc]
      _ = (x^(m+1)*y^(m+1))*(c^m*c^m.choose 2) := by
        rw [hs,pow_succ x]
        simp only [mul_assoc]
      _ = x^(m+1)*y^(m+1)*c^(m+1).choose 2 := by
        rw [← pow_add,Nat.choose_succ_succ,Nat.choose_one_right]

theorem derived_exponent_of_group_exponent {G : Type u} [Group G] {e : ℕ}
    (hc : ClassTwo G) (h : ExponentDivides e G) :
    ExponentDivides (Nat.gcd e (e.choose 2)) (commutator G) := by
  let n := Nat.gcd e (e.choose 2)
  have gen (x y : G) : ⁅x,y⁆ ^ n = 1 := by
    have hh := classTwo_mul_pow hc y x e
    rw [h,h,h,one_mul,one_mul] at hh
    exact orderOf_dvd_iff_pow_eq_one.mp
      (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (h _)) (orderOf_dvd_of_pow_eq_one hh.symm))
  intro z
  apply Subtype.ext
  have hz : z.val ∈ Subgroup.closure (commutatorSet G) := commutator_eq_closure G ▸ z.property
  change z.val ^ n = 1
  let P (g : G) (_ : g ∈ Subgroup.closure (commutatorSet G)) := g ^ n = 1
  apply Subgroup.closure_induction (p:=P) ?_ ?_ ?_ ?_ hz
  · intro x hx
    obtain ⟨y,z,rfl⟩ := mem_commutatorSet_iff.mp hx
    exact gen y z
  · exact one_pow _
  · intro x y hx hy h₁ h₂
    have hy' : y ∈ Subgroup.center G := hc.commutator_in_center (commutator_eq_closure G |>.symm ▸ hy)
    have hxy : Commute x y := Subgroup.mem_center_iff.mp hy' x
    change (x*y)^n = 1
    rw [hxy.mul_pow,h₁,h₂,one_mul]
  · intro x hx h₂
    change x⁻¹ ^ n = 1
    rw [inv_pow,h₂,inv_one]

theorem normalGroup_derivedBounded {G : Type u} [Group G] {b : Cardinal.{u}} (h : Cardinal.mk G ≤ b)
    {n : ℕ} (hc : ClassTwo G) (he : ExponentDivides n (commutator G)) :
    (normalGroup G h).isDerivedBounded n := by
  let : Group (normalGroup G h).verts := (normalGroup G h).group
  let f := commutatorMap (normalGroupIso h).symm.toMonoidHom
  have hf : Function.Injective f := commutatorMap_injective _ (normalGroupIso h).symm.injective
  exact ⟨normalGroup_classTwo h hc,fun x => hf (by rw [map_pow,he,map_one])⟩

theorem normalGroup_exponentBounded {G : Type u} [Group G] {b : Cardinal.{u}} (h : Cardinal.mk G ≤ b)
    {e : ℕ} (hc : ClassTwo G) (he : ExponentDivides e G) :
    (normalGroup G h).isExponentBounded e := by
  let : Group (normalGroup G h).verts := (normalGroup G h).group
  let f := normalGroupIso h
  exact ⟨normalGroup_classTwo h hc,exponent_map f.toMonoidHom f.surjective he⟩

#print axioms classTwo_mul_pow
#print axioms derived_exponent_of_group_exponent
end
end IU.Root.Ch17.JointGroups
