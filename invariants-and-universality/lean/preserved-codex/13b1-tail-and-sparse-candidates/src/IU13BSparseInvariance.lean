import IU13BSparseSurvival

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge TraceName

theorem value_in (g : Generic P G)
    (pair : Pairing M h) (ev : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (a : Admits L g h r) (hx : real M x)
    (e : Inclusion M N) (j : Inclusion (extension L g) N)
    (k : ∀ x, j.j ((checkInclusion L g).j x) = e.j x) :
    (extension L g).atPair (g.name U) (g.name r) (check L g x) ↔
      SyntaxTree.Evaluates N N.omega (N.power N.omega) (e.j h) (e.j M.empty)
        (e.j (M.succ M.one)) (e.j M.empty) (j.j (g.name r)) (e.j x) := by
  let E := extension L g
  let l := checkInclusion L g
  obtain ⟨m,s,W,u⟩ := a
  refine (ev g _ _ m (real_image l hx)).trans ((SyntaxTree.eval_iff s u).trans ?_)
  have tag : l.j (M.succ M.one) = E.succ E.one := by
    unfold Sets.one
    rw [l.succ,l.succ,l.zero]
  change SyntaxTree.Point E E.omega (l.j h) (l.j (M.succ M.one)) (l.j M.empty) (g.name r) at s
  rw [tag,l.zero] at s
  have a₀ := SyntaxTree.evaluate_image j (pairing_image l pair) (Candidate.tags E) s
    (U := W) (by rw [←tag,←l.zero]; exact u) (real_image l hx)
  rw [←tag,←l.zero] at a₀
  simp only [l,k] at a₀
  exact a₀.symm

end IU13B1.Sparse
