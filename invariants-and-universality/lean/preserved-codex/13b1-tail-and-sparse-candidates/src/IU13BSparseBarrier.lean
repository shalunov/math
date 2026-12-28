import IU13BSparseNoCompression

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


variable {O : IU11121.Forcing.Order V.toSets}

def Barrier (N : Presentation O) :=
  Spread V N.carrier N.edges ∧ ∀ W, V.isTrans W → V.AtMost W V.omega →
    ¬V.mem N.carrier W ∧
    ∀ (P : IU11121.Forcing.Order V.toSets) (B : Presentation P), V.mem B.carrier W →
      ∀ R, Samples N B R → ∃ G, Generic O G ∧
        ∀ Z, Generic P Z → Pull V N.carrier R Z ≠ G

theorem barrier [Countable V.obj] (ord : OrderOn V P L) (h : Spread V P L) :
    Barrier (Cross.graph ord) := by
  let N := Cross.graph ord
  have k : Spread V N.carrier N.edges := by
    change Spread V (Cross.graph ord).carrier N.edges
    rw [graph_carrier]
    obtain ⟨f,m,i,s⟩ := h
    refine ⟨f,m,i,?_⟩
    intro x y hx hy r t u v
    exact s x y hx hy r t ((N.edge _ _).mp u).2.2 ((N.edge _ _).mp v).2.2
  refine ⟨k,fun W tr c => ⟨k.excludes tr c,?_⟩⟩
  intro P B f R s
  by_contra no
  apply (pull_spread N B k s ?_).excludes tr c f
  intro G g
  exact Classical.byContradiction fun j => no ⟨G,g,fun Z z e => j ⟨Z,z,e⟩⟩

theorem cut_barrier [Countable V.obj] (sys : System V P L T D φ ψ)
    (h : V.mem V.empty a) (k : Cut V P a J) :
    Barrier (Cross.graph (cut_order sys.iter.orderOn k)) := by
  obtain ⟨Q,c⟩ := cut_exists V P V.empty
  obtain ⟨R,d⟩ := cut_exists V P (V.succ V.empty)
  have e := V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1
  obtain ⟨s,_,_,_,_,m⟩ := mount sys (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ e) c d
  exact barrier _ (root_spread s m k h)

end IU13B1.Sparse
