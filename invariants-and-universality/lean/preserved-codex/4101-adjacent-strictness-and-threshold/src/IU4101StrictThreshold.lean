import IU4101ActualStrictness
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Chart
open IU16410 IU823FO IU4101Fusion IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} (s : Setting M)

/-- A separate witness for each specified fiber, including when the true
remainder is zero. The target is an arbitrary internal set. -/
theorem avoiding_threshold (ad : IU4102.AD M.omega) {L C E Q b t Z : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q)
    (ba : IU4102.le b s.P.a) (cut : IU4101.Threshold s.P.a b t)
    (inc : IU4102.emb (IU4102.row Q t) (IU4102.el Z)) :
    ∃ d f, IU4102.tail t s.P.a d ∧ d ∈ b ∧
      IU4102.graph f (IU4102.row Q s.P.a) (IU4102.el Z) ∧
      (∀ z, ∃ A : M.obj, ∀ x, x ∈ A ↔ IU4102.row Q s.P.a x ∧ IU4102.val f x z) ∧
      ∀ z A : M.obj, (∀ x, x ∈ A ↔ IU4102.row Q s.P.a x ∧ IU4102.val f x z) →
        IU4102.emb (IU4102.el A) (IU4102.row Q d) ∧
        ¬ IU4102.emb (IU4102.row Q b) (IU4102.el A) := by
  obtain ⟨d,td,db⟩ := cut.2.1
  obtain ⟨_,_,geom,att,_⟩ := original_geometry s ad lad tw
  obtain ⟨f,g,rows,upper⟩ := IU4101.avoidingMap s.P.H s.P.hw tw s.trees.height cut.1 geom
    (IU4101.inhabitedTop s.P.H s.trees.height att) td inc
  refine ⟨d,f,td,db,g,rows,fun z A cl => ⟨upper z A cl,?_⟩⟩
  intro copy
  have rev := IU4103.compose s.P.H copy (upper z A cl)
  by_cases empty : IU4102.void d
  · exact IU4101.positiveAboveZero s.P.H s.P.hw tw lad s.trees.height geom att ba db empty rev
  exact strict_quotient_ladder s ad lad tw b d ba db rev

theorem threshold_necessary (ad : IU4102.AD M.omega) {L C E Q b t Z : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q)
    (ba : IU4102.le b s.P.a) (cut : IU4101.Threshold s.P.a b t)
    (all : IU4101.Every Q s.P.a b Z) :
    ¬ IU4102.emb (IU4102.row Q t) (IU4102.el Z) := by
  intro inc
  obtain ⟨_,f,_,_,gf,_,small⟩ := avoiding_threshold s ad lad tw ba cut inc
  obtain ⟨z,A,_,cl,copy⟩ := all f gf
  exact (small z A cl).2 copy

theorem no_direct_failure (Q : M.obj) : ¬ DirectFailure s Q := by
  rintro ⟨_,_,_,c,u,_,_,_,_,_,_,_,_,_,_,_,_,jump,_⟩
  exact no_jump_reduction s u c jump

theorem strictness_all_heights {V : Type u} [Membership V V]
    (H : IU4102.ZF V) {w α : V} (hw : IU4102.omega w) (ad : IU4102.AD w)
    (oa : IU4102.ord α) (pos : ¬ IU4102.void α) (cnt : IU4102.emb (IU4102.el α) (IU4102.el w))
    {L C E Q : V} (lad : IU4102.ladder w α L) (tw : IU4102.tower w α L C E Q) :
    ∀ b c, IU4102.le b α → c ∈ b → ¬ IU4102.emb (IU4102.row Q b) (IU4102.row Q c) := by
  obtain ⟨s,e,_⟩ := original_join H hw ad oa pos cnt
  rw [← e] at lad tw ⊢
  exact strict_quotient_ladder s ad lad tw

#print axioms avoiding_threshold
#print axioms threshold_necessary
#print axioms no_direct_failure
#print axioms strictness_all_heights
end IU4101Chart
