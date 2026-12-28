import StripIntermediate1634

/-! §16.3.4. The M₃ assertion on the named product, and proof consistency of
each of the three alternatives from finite tableau consistency of ZFC.
The two continuations are constructed from one and the same graph quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000

namespace IU1634.Native
open IU16410 (CountableModel ZFCModel)
open IU11121.Forcing
open Lock

variable {V : ZFCModel.{0}} {v : Scale V} {D : Orders v}

/-- No choice of the comparison orders' filters occurs in the statement.
The input product can be any synchronized generic over the countable ground. -/
theorem m3_product (n : CountableModel V) (D : Orders v)
    (s : Synced (prep v) D.many) :
    let W := carrier D.ground_codes.m₃ s.full (V.ordered V.empty V.empty)
    let K := inc s.full (V.ordered V.empty V.empty) v.c
    W.ZFC ∧ W.Next W.omegaTwo K ∧ W.Equinum (W.power W.omega) K ∧
      Syntax.LMSW.Four W K := by
  obtain ⟨a⟩ := D.filters n
  obtain ⟨p,hp⟩ := s.left.nonempty
  obtain ⟨q,hq⟩ := s.right.nonempty
  have l := s.left.weaker _ hp _ ((prep_top v).2 _ (s.left.valid _ hp))
  have r := s.right.weaker _ hq _ ((add_top V D.largeGrid V.laws.infinity.1.1).2 _ (s.right.valid _ hq))
  let b : D.Choices := ⟨s,a.minimal,(s.factor _ _).mpr ⟨l,r⟩,a.top₀⟩
  obtain ⟨_,_,_,z,_,_,_,m,_,j⟩ := named_m3 b
  exact ⟨z.1,z.2.2.1,m,j⟩

/-- The quotient leaving out the graph forcing and the common graph
extension both start at the locked projection of a.minimal. -/
def Continuations (a : D.Choices) : Prop :=
  let M := Canvas.System.stage a
  let T := inc a.minimal.right (base V) v.c
  CountableModel M ∧ Prepared M T ∧
  ∃ b : Canvas.System M, b.T = T ∧ ∃ G, ∃ g : Generic b.full G,
    let o := Canvas.System.blank M
    let c := b.coded M.omegaTwo
    World c g o ∧ Preserves c g o ∧ ∃ z,
      let E := model c g o z
      Canvas.System.Base E (inc g o b.T) ∧ Glass.System.Ending E ∧ Strip.Grid.Ending E

theorem continuations (a : D.Choices) (n : CountableModel V) : Continuations a := by
  obtain ⟨m,t,b,e,G,g,w,p,z,k⟩ := Canvas.System.common n a
  exact ⟨m,t,b,e,G,g,w,p,z,k,Glass.System.ending k,Strip.Grid.ending k⟩

def NamedOutcomes : Prop :=
  ∃ M : ZFCModel.{0}, CountableModel M ∧ M.GCH ∧
    ∃ v : Scale M, ∃ D : Orders v, ∃ a : D.Choices,
      NamedM3 a ∧ NamedNegative a ∧ Continuations a

theorem named_outcomes (h : Syntax.Con Syntax.ordinary) : NamedOutcomes := by
  obtain ⟨M,n,g,v,D,a,m,d⟩ := ordinary_negative h
  exact ⟨M,n,g,v,D,a,m,d,continuations a n⟩

theorem consistency_of_outcomes (w : NamedOutcomes) :
    Syntax.Con (Syntax.withSentence Syntax.fourCode.test) ∧ Syntax.PrintedB := by
  obtain ⟨M,_,_,v,D,a,m,n,c⟩ := w
  obtain ⟨_,_,_,z,_,_,_,p,_,f⟩ := m
  obtain ⟨_,l,_,_,ne⟩ := n
  obtain ⟨_,_,_,_,_,_,_,_,_,_,y,t⟩ := c
  obtain ⟨_,_,_,_,_,u,j⟩ := y
  obtain ⟨_,_,_,_,_,k,i⟩ := t
  exact ⟨Syntax.four_iff.mpr ⟨model _ _ _ z.1,_,z.2.2.1,p,f⟩,
    Syntax.printed_b_iff.mpr ⟨⟨model _ _ _ u,j⟩,⟨model _ _ _ k,i⟩,⟨model _ _ _ l.1,ne⟩⟩⟩

/-- The syntactic conclusion lists all three separate theories explicitly. -/
theorem con_lmsw56 (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence Syntax.positiveCode.test) ∧
    Syntax.Con (Syntax.withSentence Syntax.intermediateCode.test) ∧
    Syntax.Con (Syntax.withSentence Syntax.negativeCode.test) :=
  (consistency_of_outcomes (named_outcomes h)).2

end IU1634.Native

namespace IU1634
open Native
open IU16410 (ZFCModel)
open Syntax (Con ordinary withSentence fourCode PrintedB)

/-- Both clauses of the printed corollary. The first quantified assertion
uses the actual M₂ and M₃ filters. The second builds the models from the
ordinary proof-theoretic hypothesis and concludes finite consistency. -/
theorem uni_lmsw56 :
    (∀ {V : ZFCModel.{0}} {v : Scale V} {D : Orders v} (a : D.Choices), NamedM3 a) ∧
    (Con ordinary → NamedOutcomes ∧ Con (withSentence fourCode.test) ∧ PrintedB) := by
  refine ⟨fun a => named_m3 a,?_⟩
  intro h
  have w := named_outcomes h
  exact ⟨w,consistency_of_outcomes w⟩
end IU1634
