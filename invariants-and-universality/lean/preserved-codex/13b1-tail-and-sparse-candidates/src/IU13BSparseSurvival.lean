import IU13BSparseConeCode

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

def Reliable (L : Presentation P) (h p r : M.obj) :=
  P.valid p ∧ ∀ {G}, ∀ g : Generic P G, p ∈ G → Admits L g h r

theorem survival [Countable M.obj] (pair : Pairing M h)
    (ev : Evaluator L h M.empty (M.succ M.one) M.empty U) :
    InhabitedTrace L f A ↔ ∃ r p, Reliable L h p r ∧ ¬Reject L A f U p r := by
  rw [trace_case L pair ev]
  constructor
  · rintro ⟨r,p,G,g,i,a,no⟩
    obtain ⟨q,j,w⟩ := persistent L g a
    obtain ⟨s,_,k,l⟩ := g.directed p i q j
    refine ⟨r,s,⟨k.1,fun z b => w z (z.weaker _ b _ l)⟩,?_⟩
    rintro ⟨x,y,hx,hy,t,e,d⟩
    exact no ⟨x,y,hx,hy,t,e.trans k,d⟩
  rintro ⟨r,p,i,n⟩
  obtain ⟨Z,z,m⟩ := generate P i.1
  exact ⟨r,p,Z,z,m,i.2 z m,n⟩

theorem sustained (g : Generic P G)
    (u : Signal L g A f U r) (a : Admits L g h r) :
    ∃ p ∈ G, Reliable L h p r ∧ Short.Trace L A f U r p := by
  obtain ⟨q,j,w⟩ := persistent L g a
  obtain ⟨s,i,k,_⟩ := cone L g u
  obtain ⟨p,hp,l,b⟩ := g.directed q j s i
  exact ⟨p,hp,⟨l.1,fun z t => w z (z.weaker _ t _ l)⟩,
    fun _ z t => k _ z (z.weaker _ t _ b)⟩

end IU13B1.Sparse
