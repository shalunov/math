module
public import JointGroupsUnrestrictedInternalExact

/-! Theorem 15.6.1, p. 297. Given a receiving rectangular tensor, construct
one class-two group with both prescribed exponent laws. -/
@[expose] public section
open scoped Cardinal commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.GroupHost
noncomputable section

def Laws (m n : ℕ) (G : Type u) [Group G] : Prop :=
  ClassTwo G ∧ ExponentDivides m G ∧ ExponentDivides n (commutator G)

def Universal (c : Cardinal.{u}) (m n : ℕ) : Prop :=
  ∃ (H : Type u) (_ : Group H), Cardinal.mk H ≤ c ∧ Laws m n H ∧
    ∀ (G : Type u) [Group G], Cardinal.mk G ≤ c → Laws m n G →
      ∃ e : G →* H, Function.Injective e

variable {c : Cardinal.{u}} {m n : ℕ}

/-- For the abelian case one only needs the m-torsion of DΛ.
For m = 0 this is all of DΛ. -/
theorem abelian (hc : ℵ₀ ≤ c) (m : ℕ) : Universal c m 1 := by
  let U := killedBy (SmallDivisible c) m
  let H := Multiplicative U
  have hsize : Cardinal.mk H ≤ c :=
    (Cardinal.mk_subtype_le _).trans_eq (smallDivisible_card hc)
  have hclass : ClassTwo H := fun x y z => mul_comm x ⁅y,z⁆
  have hpow : ExponentDivides m H := fun x => Subtype.ext (mem_killedBy.mp x.toAdd.property)
  have hder : ExponentDivides 1 (commutator H) := by
    intro x
    rw [pow_one]
    apply Subtype.ext
    exact Subgroup.mem_bot.mp (show x.val ∈ (⊥ : Subgroup H) from
      (commutator_eq_bot H) ▸ x.property)
  refine ⟨H,inferInstance,hsize,⟨hclass,hpow,hder⟩,?_⟩
  rintro G inst hG ⟨_,hp,hd⟩
  have hcomm (x y : G) : x * y = y * x := by
    have h := hd (commutatorUnit x y)
    rw [pow_one] at h
    exact commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val h)
  let : CommGroup G := { inst with mul_comm := hcomm }
  obtain ⟨e,he⟩ := embeds_small_divisible (Additive G) hG
  have hmem (x : Additive G) : e x ∈ U := by
    apply mem_killedBy.mpr
    have hz : m • x = 0 := hp x.toMul
    rw [← map_nsmul,hz,map_zero]
  let g := e.codRestrict U hmem
  have hg : Function.Injective g := fun _ _ h => he (congrArg Subtype.val h)
  exact ⟨g.toMultiplicative,hg⟩

/-- With both exponents unrestricted, use the public class-two construction
of Theorem 15.1.1, passing from a guest to its normalized presentation. -/
theorem unrestricted (hc : ℵ₀ ≤ c) (H : BoundedTensorCode c 0)
    (hH : ∀ A : BoundedTensorCode c 0, BoundedTensorReceives A H) : Universal c 0 0 := by
  let B := classTwoRectHost H hc
  let : Group B.val.verts := B.val.group
  refine ⟨B.val.verts,B.val.group,guest_size_of_boundedCode B.val,
    ⟨B.property,fun _ => pow_zero _,fun _ => pow_zero _⟩,?_⟩
  rintro G inst hG ⟨hg,_,_⟩
  let A : ClassTwoCode c := ⟨normalGroup G hG,normalGroup_classTwo hG hg⟩
  let : Group A.val.verts := A.val.group
  obtain ⟨X,hX⟩ := classTwo_requests_rectangle hc le_rfl A
  obtain ⟨e,he⟩ := hX H (hH X)
  let g := normalGroupIso hG
  exact ⟨e.comp g.toMonoidHom,he.comp g.injective⟩

/-- The bounded pairing already controls the exponent of the derived group. -/
theorem derived (hc : ℵ₀ ≤ c) (hn : 0 < n) (H : BoundedTensorCode c n)
    (hH : ∀ A : BoundedTensorCode c n, BoundedTensorReceives A H) : Universal c 0 n := by
  let : AddCommGroup H.left.verts := H.left.agroup
  let : AddCommGroup H.right.verts := H.right.agroup
  refine ⟨DerivedTensorHost H,inferInstance,derivedTensorHost_card H hc,
    ⟨PairingGroup.classTwo,fun _ => pow_zero _,passivePairing_derived_killed _ H.left.killed⟩,?_⟩
  rintro G inst hG ⟨hg,_,hd⟩
  obtain ⟨A,hA⟩ := boundedGroup_request_tensor hg hn hd hc le_rfl hG
  exact hA H (hH A)

/-- Passing to a subgroup preserves the commutator exponent bound. -/
theorem derived_subgroup {G : Type u} [Group G] (S : Subgroup G)
    (hd : ExponentDivides n (commutator G)) : ExponentDivides n (commutator S) := by
  intro x
  apply commutatorMap_injective S.subtype Subtype.val_injective
  rw [map_pow,hd,map_one]

/-- The two divisibilities ensure the m-slice of the very same pairing
contains the full guest image and still satisfies the n-bound. -/
theorem bounded (hc : ℵ₀ ≤ c) (hn : 0 < n) (hm : n ∣ m) (hbin : n ∣ m.choose 2)
    (H : BoundedTensorCode c n)
    (hH : ∀ A : BoundedTensorCode c n, BoundedTensorReceives A H) : Universal c m n := by
  let : AddCommGroup H.left.verts := H.left.agroup
  let : AddCommGroup H.right.verts := H.right.agroup
  let S := ExponentTensorHost H hm
  have hd : ExponentDivides n (commutator (DerivedTensorHost H)) :=
    passivePairing_derived_killed _ H.left.killed
  refine ⟨S,inferInstance,exponentTensorHost_card H hc hm,
    ⟨ClassTwo.subgroup PairingGroup.classTwo S,
      boundedSlice_exponent _ H.left.killed hm H.right.killed hbin,derived_subgroup S hd⟩,?_⟩
  rintro G inst hG ⟨hg,hp,hg'⟩
  obtain ⟨A,hA⟩ := boundedGroup_request_tensor hg hn hg' hc le_rfl hG
  obtain ⟨e,he⟩ := hA H (hH A)
  have hmem (x : G) : e x ∈ S :=
    (boundedSlice_iff _ H.left.killed hm H.right.killed hbin (e x)).mpr
      (by rw [← map_pow,hp,map_one])
  exact ⟨e.codRestrict S hmem,fun _ _ h => he (congrArg Subtype.val h)⟩

#print axioms abelian
#print axioms unrestricted
#print axioms derived
#print axioms bounded
end
end IU.Root.Ch17.JointGroups.Boundary.GroupHost
