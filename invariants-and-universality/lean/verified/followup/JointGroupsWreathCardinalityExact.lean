module
public import JointGroupsRightWreathExact
public import Mathlib.Algebra.Group.Pi.Lemmas

@[expose] public section
open scoped Classical Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem bounded_group_carrier_le {b : Cardinal.{u}} (G : BoundedGroup b) : Cardinal.mk G.verts ≤ b :=
  (Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType b)

def boundedGroupMultiplicationCode {b : Cardinal.{u}} (G : BoundedGroup b) :
    Set (Slot b) × Set (Slot b × Slot b × Slot b) :=
  letI := G.group
  (G.verts,{t | ∃ a c : G.verts, a.val = t.1 ∧ c.val = t.2.1 ∧ (a*c).val = t.2.2})

theorem boundedGroupMultiplicationCode_same {b : Cardinal.{u}} {G H : BoundedGroup b}
    (he : boundedGroupMultiplicationCode G = boundedGroupMultiplicationCode H) :
    Nonempty (@MulEquiv G.verts H.verts G.group.toMul H.group.toMul) := by
  have hS := congrArg Prod.fst he
  rcases G with ⟨S,g⟩
  rcases H with ⟨T,h⟩
  change S = T at hS
  subst T
  refine ⟨@MulEquiv.mk S S g.toMul h.toMul (Equiv.refl S) (fun a c => ?_)⟩
  let v : S := g.mul a c
  have hv : (a.val,c.val,v.val) ∈ (boundedGroupMultiplicationCode ⟨S,g⟩).2 :=
    ⟨a,c,rfl,rfl,rfl⟩
  rw [he] at hv
  obtain ⟨a',c',ha,hc,hh⟩ := hv
  have e₁ : a' = a := Subtype.ext ha
  have e₂ : c' = c := Subtype.ext hc
  subst a'; subst c'
  exact Subtype.ext hh.symm

theorem multiplication_code_ambient_le {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) :
    Cardinal.mk (Set (Slot b) × Set (Slot b × Slot b × Slot b)) ≤ 2 ^ b := by
  simp only [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_set,Cardinal.mk_ord_toType,
    Cardinal.mul_eq_self hb,Cardinal.mul_eq_self (hb.trans (Cardinal.cantor b).le),le_refl]

theorem rightWreath_card_le {A Q : Type u} [Group A] [Group Q] {b θ : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hθb : θ ≤ b) (hp : b ^ θ = b) (hA : Cardinal.mk A ≤ b) (hQ : Cardinal.mk Q ≤ θ) :
    Cardinal.mk (RightWreath A Q) ≤ b := by
  let e : RightWreath A Q ≃ (Q → A) × Q :=
    ⟨fun x => (x.base,x.top),fun x => ⟨x.1,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Cardinal.mk_congr e,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_arrow,
    Cardinal.lift_id,Cardinal.lift_id]
  have h : Cardinal.mk A ^ Cardinal.mk Q ≤ b :=
    ((Cardinal.power_le_power_right hA).trans (Cardinal.power_le_power_left
      (ne_of_gt (Cardinal.aleph0_pos.trans_le hb)) hQ)).trans_eq hp
  exact (mul_le_mul' h (hQ.trans hθb)).trans_eq (Cardinal.mul_eq_self hb)

def smallGroupJoinGenerator {I : Type u} (A : I → Type u) [∀ i,Group (A i)] (a : Σ i, A i) :
    ∀ i, A i := Pi.mulSingle a.1 a.2

abbrev SmallGroupJoin {I : Type u} (A : I → Type u) [∀ i,Group (A i)] :=
  Subgroup.closure (Set.range (smallGroupJoinGenerator A))

theorem smallGroupJoin_card {I : Type u} (A : I → Type u) [∀ i,Group (A i)]
    {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b) (hA : ∀ i, Cardinal.mk (A i) ≤ b) :
    Cardinal.mk (SmallGroupJoin A) ≤ b := by
  apply subgroup_closure_card_le hb
  refine Cardinal.mk_range_le.trans ?_
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_mk_mul_iSup _).trans
    ((mul_le_mul' hI (ciSup_le' hA)).trans_eq (Cardinal.mul_eq_self hb))

def smallGroupJoinIn {I : Type u} (A : I → Type u) [∀ i,Group (A i)] (i : I) :
    A i →* SmallGroupJoin A where
  toFun a := ⟨Pi.mulSingle i a,Subgroup.subset_closure ⟨⟨i,a⟩,rfl⟩⟩
  map_one' := Subtype.ext (Pi.mulSingle_one i)
  map_mul' a b := Subtype.ext (Pi.mulSingle_mul i a b)

theorem smallGroupJoinIn_injective {I : Type u} (A : I → Type u) [∀ i,Group (A i)] (i : I) :
    Function.Injective (smallGroupJoinIn A i) := by
  intro x y h
  have he := congrArg (fun z : SmallGroupJoin A => z.val i) h
  change Pi.mulSingle i x i = Pi.mulSingle i y i at he
  simpa only [Pi.mulSingle_eq_same] using he

#print axioms smallGroupJoin_card
end
end IU.Root.Ch17.JointGroups
