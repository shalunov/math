import IU13BSparseRefutation

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


variable {O : IU11121.Forcing.Order V.toSets} (N : Presentation O)
  {h : V.obj}

def InhabitedTrace (N : Presentation O) (f A : V.obj) :=
  ∃ G, ∃ g : Generic O G,
    let E := extension N g
    ∃ t B W, (∀ U, E.mem U t ↔ CantorOpen E U) ∧ Generated E (C E) t B ∧ E.mem W B ∧
      ∀ x y, real V x → real V y →
        E.atPair (g.name f) (check N g x) (check N g y) →
          (E.mem (check N g x) W ↔ V.atPair A x y)

theorem trace_case [Countable V.obj] (pair : Pairing V h)
    (ev : Evaluator N h V.empty (V.succ V.one) V.empty U) :
    InhabitedTrace N f A ↔ ∃ r p G, ∃ g : Generic O G,
      p ∈ G ∧ Admits N g h r ∧ ¬Reject N A f U p r := by
  constructor
  · rintro ⟨G,g,t,B,W,top,s,i,l⟩
    obtain ⟨r,b,k⟩ := admits N g pair top s i
    have y : Signal N g A f U r := by
      refine ⟨b.1,?_⟩
      intro x y hx hy d
      exact (ev g _ _ b.1 (real_image (checkInclusion N g) hx)).trans
        ((SyntaxTree.eval_iff b.2.1 k).trans (l x y hx hy d))
    obtain ⟨p,hp,a,_⟩ := cone N g y
    refine ⟨r,p,G,g,hp,b,?_⟩
    rintro ⟨x,y,hx,hy,q,t,d⟩
    obtain ⟨F,z,j⟩ := generate O t.1
    exact (d z j).2 (a _ z (z.weaker _ j _ t) x y hx hy (d z j).1)
  rintro ⟨r,p,G,g,hp,b,k⟩
  obtain ⟨t,B,W,top,s,i,l⟩ := code_event N g b ev
  refine ⟨G,g,t,B,W,top,s,i,?_⟩
  intro x y hx hy d
  exact (l x hx).symm.trans (Classical.byContradiction fun n => k (refute N g hp d hx hy n))

end IU13B1.Sparse
