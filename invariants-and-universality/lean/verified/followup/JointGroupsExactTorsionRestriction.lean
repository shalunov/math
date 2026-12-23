module
public import JointGroupsUnrestrictedTensorPairExact
public import JointGroupsCircleTorsionExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev forgetRectBound {a : Cardinal.{u}} {n : ℕ} (A : BoundedTensorCode a n) : BoundedTensorCode a 0 :=
  letI := A.left.agroup
  letI := A.right.agroup
  letI := A.color.agroup
  ⟨⟨A.left.verts,A.left.agroup,fun _ => zero_nsmul _⟩,
   ⟨A.right.verts,A.right.agroup,fun _ => zero_nsmul _⟩,
   ⟨A.color.verts,A.color.agroup,fun _ => zero_nsmul _⟩,A.form⟩

section Trim
variable {b : Cardinal.{u}} (H : BoundedTensorCode b 0) (n : ℕ)
local instance rectTorsionLeft : AddCommGroup H.left.verts := H.left.agroup
local instance rectTorsionRight : AddCommGroup H.right.verts := H.right.agroup
local instance rectTorsionColor : AddCommGroup H.color.verts := H.color.agroup

abbrev RectLeftTorsion := killedBy H.left.verts n
abbrev RectRightTorsion := killedBy H.right.verts n
abbrev RectColorTorsion := killedBy H.color.verts n

theorem rectForm_mem_killed (x : RectLeftTorsion H n) (y : RectRightTorsion H n) :
    H.form x.val y.val ∈ RectColorTorsion H n := by
  apply mem_killedBy.mpr
  have h0 : n • x.val = 0 := mem_killedBy.mp x.property
  have h := congrArg (fun F : H.right.verts →+ H.color.verts => F y.val) (map_nsmul H.form n x.val)
  rw [h0,map_zero] at h
  simpa only [AddMonoidHom.nsmul_apply,AddMonoidHom.zero_apply] using h.symm

def rectTorsionForm : RectLeftTorsion H n →+ RectRightTorsion H n →+ RectColorTorsion H n where
  toFun x :=
    ((H.form x.val).comp (RectRightTorsion H n).subtype).codRestrict (RectColorTorsion H n)
      (rectForm_mem_killed H n x)
  map_zero' := by ext1 y; apply Subtype.ext; simp
  map_add' x y := by
    ext1 z
    apply Subtype.ext
    change (H.form (x.val+y.val)) z.val = (H.form x.val) z.val + (H.form y.val) z.val
    exact congrArg (fun f : H.right.verts →+ H.color.verts => f z.val) (H.form.map_add x.val y.val)

theorem killedSort_card (X : AbCode b) :
    letI := X.agroup
    Cardinal.mk (killedBy X.verts n) ≤ b :=
  (Cardinal.mk_subtype_le _).trans (abBounded_size X)

theorem torsion_kills {X : Type u} [AddCommGroup X] (x : killedBy X n) : n • x = 0 :=
  Subtype.ext (mem_killedBy.mp x.property)

abbrev trimmedIntegralRect : BoundedTensorCode b n :=
  normalTensor (torsion_kills n) (torsion_kills n) (torsion_kills n)
    (killedSort_card n H.left) (killedSort_card n H.right) (killedSort_card n H.color)
    (rectTorsionForm H n)

theorem trimmedIntegralRect_receives {a : Cardinal.{u}} (A : BoundedTensorCode a n)
    (h : BoundedTensorReceives (forgetRectBound A) H) :
    BoundedTensorReceives A (trimmedIntegralRect H n) := by
  let : AddCommGroup A.left.verts := A.left.agroup
  let : AddCommGroup A.right.verts := A.right.agroup
  let : AddCommGroup A.color.verts := A.color.agroup
  let : AddCommGroup (trimmedIntegralRect H n).left.verts := (trimmedIntegralRect H n).left.agroup
  let : AddCommGroup (trimmedIntegralRect H n).right.verts := (trimmedIntegralRect H n).right.agroup
  let : AddCommGroup (trimmedIntegralRect H n).color.verts := (trimmedIntegralRect H n).color.agroup
  obtain ⟨L,R,C,hL,hR,hC,hF⟩ := h
  let l : A.left.verts →+ RectLeftTorsion H n := L.codRestrict _ (fun x =>
    mem_killedBy.mpr (by rw [← map_nsmul,A.left.killed x,map_zero]))
  let r : A.right.verts →+ RectRightTorsion H n := R.codRestrict _ (fun y =>
    mem_killedBy.mpr (by rw [← map_nsmul,A.right.killed y,map_zero]))
  let z : A.color.verts →+ RectColorTorsion H n := C.codRestrict _ (fun x =>
    mem_killedBy.mpr (by rw [← map_nsmul,A.color.killed x,map_zero]))
  let : AddCommGroup (normalAb (torsion_kills n) (killedSort_card n H.left)).verts :=
    (normalAb (torsion_kills n) (killedSort_card n H.left)).agroup
  let : AddCommGroup (normalAb (torsion_kills n) (killedSort_card n H.right)).verts :=
    (normalAb (torsion_kills n) (killedSort_card n H.right)).agroup
  let : AddCommGroup (normalAb (torsion_kills n) (killedSort_card n H.color)).verts :=
    (normalAb (torsion_kills n) (killedSort_card n H.color)).agroup
  let E₁ := normalAbIso (torsion_kills n) (killedSort_card n H.left)
  let E₂ := normalAbIso (torsion_kills n) (killedSort_card n H.right)
  let E₃ := normalAbIso (torsion_kills n) (killedSort_card n H.color)
  refine ⟨E₁.toAddMonoidHom.comp l,E₂.toAddMonoidHom.comp r,E₃.toAddMonoidHom.comp z,
    E₁.injective.comp (fun _ _ h => hL (congrArg Subtype.val h)),
    E₂.injective.comp (fun _ _ h => hR (congrArg Subtype.val h)),
    E₃.injective.comp (fun _ _ h => hC (congrArg Subtype.val h)),fun x y => ?_⟩
  change E₃ (rectTorsionForm H n (E₁.symm (E₁ (l x))) (E₂.symm (E₂ (r y)))) =
    E₃ (z (A.form x y))
  simp only [AddEquiv.symm_apply_apply]
  apply congrArg E₃
  exact Subtype.ext (hF x y)
end Trim

theorem bounded_rect_cover_of_integral {a b q : Cardinal.{u}} (n : ℕ) :
    BoundedTensorCover 0 a b q → BoundedTensorCover n a b q :=
  cofinalAt_of_coding forgetRectBound (fun H => trimmedIntegralRect H n)
    (fun A H h => trimmedIntegralRect_receives H n A h) q

#print axioms bounded_rect_cover_of_integral
end
end IU.Root.Ch17.JointGroups
