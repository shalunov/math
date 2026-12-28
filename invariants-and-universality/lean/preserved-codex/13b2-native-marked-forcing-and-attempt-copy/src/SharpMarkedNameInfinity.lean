import SharpMarkedNameZF

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The actual receiving natural-number object supplies Infinity in
the literal transitive name image. No Choice is asserted. -/
theorem SharpActualInnerZF.actual_omega {E : ZFCModel.{0}} {I : E.obj → Prop}
    (z : SharpActualInnerZF E I) :
    I E.omega ∧ E.mem E.empty E.omega ∧
      ∀ x, E.mem x E.omega →
        I x ∧ I (E.succ x) ∧ E.mem (E.succ x) E.omega ∧
          ∀ y, I y → (E.mem y (E.succ x) ↔ E.mem y x ∨ y = x) := by
  have w := z.ordinals _ E.omega_ord
  refine ⟨w,E.laws.infinity.1.1,?_⟩
  intro x xw
  have sw := E.laws.infinity.1.2 x xw
  exact ⟨z.transitive _ _ w xw,z.transitive _ _ w sw,sw,fun y _ => E.mem_succ x y⟩

variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

/-- The exact original generic image is a transitive model of the recorded
ordinary ZF clauses, with its genuine interpreted omega as the Infinity
witness. The forcing, its present order, and the old mark are unchanged. -/
theorem sharp_marked_actual_name_ZF_infinity (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges) :
    SharpActualInnerZF (extension M g) (sharpMarkedGenericImage M g B) ∧
      sharpMarkedGenericImage M g B (extension M g).omega ∧
      (extension M g).mem (extension M g).empty (extension M g).omega ∧
      ∀ x, (extension M g).mem x (extension M g).omega →
        sharpMarkedGenericImage M g B x ∧
        sharpMarkedGenericImage M g B ((extension M g).succ x) ∧
        (extension M g).mem ((extension M g).succ x) (extension M g).omega :=
  let z := sharp_marked_name_image_ZF M g pc lc
  let w := z.actual_omega
  ⟨z,w.1,w.2.1,fun x h => ⟨(w.2.2 x h).1,(w.2.2 x h).2.1,(w.2.2 x h).2.2.1⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
