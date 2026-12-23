module
public import JointGroupsBoundedTensorPaddingExact

@[expose] public section
open scoped Cardinal commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section ReadHost
variable {b : Cardinal.{u}} (H : BoundedGroup b)
local instance boundedReadOriginalGroup : Group H.verts := H.group
variable {n : ℕ} (hc : ClassTwo H.verts) (hd : ExponentDivides n (commutator H.verts))

abbrev Visible := Additive (CenterQuotient H.verts)
abbrev Deriv := Additive (commutator H.verts)
abbrev PassiveSlots (b : Cardinal.{u}) (n : ℕ) := killedBy (SmallDivisible b) n

include hd in
theorem visible_killed (x : Visible H) :
    letI := centerQuotientCommGroup hc
    n • x = 0 := centerQuotient_exponent_of_derived hc hd x.toMul

include hd in
theorem deriv_killed (x : Deriv H) : n • x = 0 := hd x.toMul

theorem visible_size : Cardinal.mk (Visible H) ≤ b :=
  (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center H.verts))).trans
    (guest_size_of_boundedCode H)

theorem deriv_size : Cardinal.mk (Deriv H) ≤ b :=
  (Cardinal.mk_subtype_le _).trans (guest_size_of_boundedCode H)

abbrev ReadAxis := Visible H × PassiveSlots b n

include hd in
theorem readAxis_killed (x : ReadAxis (n:=n) H) :
    letI := centerQuotientCommGroup hc
    n • x = 0 :=
  Prod.ext (visible_killed H hc hd _) (Subtype.ext (mem_killedBy.mp x.2.property))

theorem readAxis_size (hb : ℵ₀ ≤ b) : Cardinal.mk (ReadAxis (n:=n) H) ≤ b := by
  simp only [Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul' (visible_size H)
    ((Cardinal.mk_subtype_le _).trans (smallDivisible_card hb).le)).trans_eq (Cardinal.mul_eq_self hb)

def derivedReadForm :
    letI := centerQuotientCommGroup hc
    letI := derivedCommGroup hc
    ReadAxis (n:=n) H →+ ReadAxis (n:=n) H →+ Deriv H :=
  letI := centerQuotientCommGroup hc
  letI := derivedCommGroup hc
  formPullback (AddMonoidHom.fst _ _) (AddMonoidHom.fst _ _) (commutatorForm hc (MonoidHom.id _))

def boundedTensorRead (hb : ℵ₀ ≤ b) : BoundedTensorCode b n :=
  letI := centerQuotientCommGroup hc
  letI := derivedCommGroup hc
  normalTensor (readAxis_killed H hc hd) (readAxis_killed H hc hd) (deriv_killed H hd)
    (readAxis_size H hb) (readAxis_size H hb) (deriv_size H) (derivedReadForm H hc)

end ReadHost

theorem embed_passiveSlots {A : Type u} [AddCommGroup A] {b : Cardinal.{u}} {n : ℕ}
    (hD : ∀ x : A, n • x = 0) (hA : Cardinal.mk A ≤ b) :
    ∃ e : A →+ PassiveSlots b n, Function.Injective e := by
  obtain ⟨f,hf⟩ := embeds_small_divisible A hA
  let e := f.codRestrict (killedBy (SmallDivisible b) n) (fun x => mem_killedBy.mpr (by
    rw [← map_nsmul,hD,map_zero]))
  exact ⟨e,fun _ _ h => hf (congrArg Subtype.val h)⟩

section LiftMaps
variable {a c : Cardinal.{u}} {n : ℕ} (A : BoundedTensorCode a n)
local instance boundedReadInputLeftAddGroup : AddCommGroup A.left.verts := A.left.agroup
local instance boundedReadInputRightAddGroup : AddCommGroup A.right.verts := A.right.agroup
local instance boundedReadInputColorAddGroup : AddCommGroup A.color.verts := A.color.agroup

theorem boundedTensor_into_normalized
    {L R D : Type u} [AddCommGroup L] [AddCommGroup R] [AddCommGroup D]
    (hl : ∀ x : L, n • x = 0) (hr : ∀ x : R, n • x = 0) (hd : ∀ x : D, n • x = 0)
    (sl : Cardinal.mk L ≤ c) (sr : Cardinal.mk R ≤ c) (sd : Cardinal.mk D ≤ c)
    (t : L →+ R →+ D)
    (l : A.left.verts →+ L) (r : A.right.verts →+ R) (d : A.color.verts →+ D)
    (hli : Function.Injective l) (hri : Function.Injective r) (hdi : Function.Injective d)
    (h : ∀ x y, t (l x) (r y) = d (A.form x y)) :
    BoundedTensorReceives A (normalTensor hl hr hd sl sr sd t) := by
  let : AddCommGroup (normalAb hl sl).verts := (normalAb hl sl).agroup
  let : AddCommGroup (normalAb hr sr).verts := (normalAb hr sr).agroup
  let : AddCommGroup (normalAb hd sd).verts := (normalAb hd sd).agroup
  let L' := normalAbIso hl sl
  let R' := normalAbIso hr sr
  let D' := normalAbIso hd sd
  refine ⟨L'.toAddMonoidHom.comp l,R'.toAddMonoidHom.comp r,D'.toAddMonoidHom.comp d,
    L'.injective.comp hli,R'.injective.comp hri,D'.injective.comp hdi,fun x y => ?_⟩
  change D' (t (L'.symm (L' (l x))) (R'.symm (R' (r y)))) = D' (d (A.form x y))
  rw [L'.symm_apply_apply,R'.symm_apply_apply,h]
end LiftMaps

#print axioms boundedTensor_into_normalized
end
end IU.Root.Ch17.JointGroups
