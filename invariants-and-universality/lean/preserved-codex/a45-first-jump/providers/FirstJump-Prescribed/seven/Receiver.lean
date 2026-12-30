import FirstJump.Prescribed

namespace FirstJump.Prescribed.Receiver

open MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114

theorem borel
    (iv : ∀ f : Tape → Tape, Measurable f → RR.Invariant f →
      RR.Cone (fun x => ActualTuringLe x (f x) ∧ ActualTuringLe (f x) (jumpTape x)) →
      RR.Cone (fun x => actualDegree (f x) = actualDegree x) ∨
      RR.Cone (fun x => actualDegree (f x) = actualDegree (jumpTape x)))
    {f : Tape → Tape} (hf : Measurable f) (hi : RR.Invariant f)
    (h : RR.Cone (fun x => RR.Strict x (f x) ∧ ActualTuringLe (f x) (jumpTape x))) :
    RR.Cone (fun b => ∀ y, actualDegree (f b) = actualDegree y →
      ∀ g, DenseOpens (jumpTape y) g → OneGeneric b g ∧ Conclusion f b y g) :=
  section_seven iv hf hi h

universe u
open IU823FO IU8111 IU8114 in
theorem model
    (iv : ∀ M : Model.{u}, AD M → DC M → ∀ F : IU823FO.Real M → M.obj,
      RR.Internal.DegreeMap F →
      RR.Internal.OnCone (fun x => ∃ z, F x = degree z ∧ TLe x z ∧ TLe z (jump x)) →
      RR.Internal.OnCone (fun x => F x = degree x) ∨
      RR.Internal.OnCone (fun x => F x = degree (jump x)))
    {M : Model.{u}} (ad : AD M) (dc : DC M) {F : IU823FO.Real M → M.obj}
    (hf : RR.Internal.DegreeMap F)
    (h : RR.Internal.OnCone (fun x => ∃ z, F x = degree z ∧ TLe x z ∧ ¬ TLe z x ∧ TLe z (jump x))) :
    RR.Internal.OnCone (fun b => ∀ y, F b = degree y →
      ∀ g, Internal.DenseOpens (jump y) g → Internal.OneGeneric b g ∧ Internal.Conclusion F b y g) :=
  Internal.section_seven iv ad dc hf h

#print axioms borel
#print axioms model
#check @borel
#check @model
#print FirstJump.Prescribed.BorelInterval
#print FirstJump.Prescribed.DenseOpens
#print FirstJump.Prescribed.OneGeneric
#print FirstJump.Prescribed.Conclusion
#print FirstJump.Prescribed.ConstantApprox
#print FirstJump.Prescribed.Coincidence
#print FirstJump.Prescribed.Matches
#print FirstJump.Prescribed.Internal.ADInterval
#print FirstJump.Prescribed.Internal.DenseOpens
#print FirstJump.Prescribed.Internal.OneGeneric
#print FirstJump.Prescribed.Internal.Conclusion
#print FirstJump.Prescribed.Internal.Below
#print FirstJump.Prescribed.Internal.ConstantApprox
#print FirstJump.Prescribed.Internal.Coincidence
#print FirstJump.Prescribed.Internal.Matches
#check @FirstJump.Prescribed.section_seven
#check @FirstJump.Prescribed.Internal.section_seven
#check @FirstJump.Prescribed.consequence
#check @FirstJump.Prescribed.Internal.consequence
#check @FirstJump.Prescribed.jump_cone
#check @FirstJump.Prescribed.Internal.jump_cone
#check @FirstJump.Prescribed.with_random
#check @FirstJump.Prescribed.Internal.with_random
#check @FirstJump.Prescribed.pointwise
#check @FirstJump.Prescribed.Internal.pointwise
#check @FirstJump.Prescribed.constant_approx
#check @FirstJump.Prescribed.Internal.constant_approx
#check @FirstJump.Prescribed.prescribed_generic
#check @FirstJump.Prescribed.Internal.prescribed_generic
#check @FirstJump.Prescribed.generic_jump
#check @FirstJump.Prescribed.Internal.generic_jump
#check @FirstJump.Prescribed.dense_input
#check @FirstJump.Prescribed.Internal.dense_input
#check @FirstJump.Prescribed.genuine
#check @FirstJump.Prescribed.Internal.genuine
#check @FirstJump.Prescribed.decision
#check @FirstJump.Prescribed.Internal.decision
#check @FirstJump.Prescribed.finite_matches
#check @FirstJump.Prescribed.Internal.finite_matches
#check @FirstJump.Prescribed.row_tail
#check @FirstJump.Prescribed.test_semi
#check @FirstJump.Prescribed.halts_iff
#check @FirstJump.Prescribed.Internal.partial_test
#check @FirstJump.Prescribed.Internal.sparse
#check @FirstJump.Prescribed.Internal.row_unique
#check @FirstJump.Prescribed.Internal.question_spec
#print axioms FirstJump.Prescribed.section_seven
#print axioms FirstJump.Prescribed.Internal.section_seven
end FirstJump.Prescribed.Receiver
