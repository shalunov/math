import IU13BSparseDeviation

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

def Collision (L : Presentation P) (h r K f U b D q : M.obj)
    (yes : Bool) (θ : Formula) (w x y : M.obj) :=
  real M x ∧ real M y ∧ ¬M.mem x D ∧ ¬Can M yes L.carrier L.edges r K f U b x y ∧
    ∃ T' C' E' r' K' f' U' b' t' F, Decoded M yes θ w x y T' C' E' r' K' f' U' b' t' ∧
    M.mem t' F ∧ Induced M T' C' E' (SetOf M F) ∧ Evaluated (unit M) F yes r' K' f' U' b' x y ∧
    ∃ p, Refines P p q ∧ ∀ {G}, ∀ g : Generic P G, p ∈ G →
      let N := extension L g
      let j := checkInclusion L g
      N.mem (g.name r) (g.name K) ∧ N.atPair (g.name f) (j.j x) (j.j y) ∧
      ¬sign yes (N.atPair (g.name U) (g.name b) (j.j x)) ∧
      ∀ Z I, Induced M T' C' E' Z → Visible j I Z → t' ∈ Z →
        let read := fun t => interpret N I (j.j t)
        Evaluated j I yes r' K' f' U' b' x y ∧
        (¬real N (read b') ∨ Difference N (read b') (g.name b) ∨
          ¬(N.atPair (read U') (read b') (j.j x) ↔
            SyntaxTree.Evaluates N N.omega (N.power N.omega) (j.j h) (j.j M.empty)
              (j.j (M.succ M.one)) (j.j M.empty) (read b') (j.j x)))

theorem collision [Countable M.obj]
    (rd : Short.Reads L r K b z p q) (fr : Free L f q D)
    (ev : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (rb : ∀ {G}, ∀ g : Generic P G, real (extension L g) (g.name b))
    (hx : real M x) (hy : real M y) (nx : ¬M.mem x D) (s : Report M yes θ w x y)
    (n : ¬Can M yes L.carrier L.edges r K f U b x y) :
    Collision L h r K f U b D q yes θ w x y := by
  obtain ⟨T',C',E',r',K',f',U',b',t',a⟩ := s
  obtain ⟨F,i,l,d⟩ := a.internal
  obtain ⟨t,k,o⟩ := fr x y hx hy nx
  refine ⟨hx,hy,nx,n,T',C',E',r',K',f',U',b',t',F,a,i,l,d,t,k,?_⟩
  intro G g m N j
  have v := (rd.2 G g).1 (g.weaker _ m _ k)
  have f₀ := o G g m
  have no : ¬sign yes (N.atPair (g.name U) (g.name b) (j.j x)) :=
    fun p => n ((can_iff L _ _ _ _ _ _ _ _).mpr ⟨_,g,v,f₀,p⟩)
  exact ⟨v,f₀,no,fun _ _ e c i => ⟨a.value e c i,deviation L g hx ev (rb g) no a e c i⟩⟩

end IU13B1.Sparse
