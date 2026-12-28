import CommonEndings1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {τ : ZFSet.{u}}

structure FirstOutcome (D : FirstStages M a c t) (b : ZFSet.{u}) (G : Set D.full.Conditions) :
    Prop where
  inputs : Generic D.prep (D.m3.left G) ∧ Generic D.reals (D.m3.right G)
  closed : ClosedIn D.prep
  chain : Chain D.prep a
  old : ∀ I ∈ M, Below M I omega → ∀ X ∈ M, ∀ F ∈ extension D.prep (D.m3.left G),
    IsFunc I X F → F ∈ M
  arithmetic :
    let N := extension D.prep (D.m3.left G)
    Next N omega a ∧ Next N a b ∧ Next N b c ∧ PowerSize N omega a ∧
      ∃ W, Sequences N omega c W ∧ EqualSize N W c
  before : UniversalFour (extension D.prep (D.m3.left G)) c
  finalSize :
    let N := extension D.full G
    Next N omega a ∧ Next N a b ∧ Next N b c ∧ PowerSize N omega c
  faces : ∀ i : Fin 4, faceGraph c i ∈ M ∧ faceGraph c i ∈ extension D.full G ∧
    IsFunc (quads c) (triples c) (faceGraph c i)
  coordinates : ∀ x ∈ c, ∀ y ∈ c, ∀ z ∈ c, ∀ w ∈ c,
    pair (quad x y z w) (tuple y z w) ∈ faceGraph c 0 ∧
    pair (quad x y z w) (tuple x z w) ∈ faceGraph c 1 ∧
    pair (quad x y z w) (tuple x y w) ∈ faceGraph c 2 ∧
    pair (quad x y z w) (tuple x y z) ∈ faceGraph c 3
  universal : UniversalFour (extension D.full G) c

include B v in
theorem first_outcome (D : FirstStages M a c t) {G : Set D.full.Conditions} (g : Generic D.full G) :
    FirstOutcome D b G := by
  obtain ⟨k,y⟩ := prep_arithmetic B v D g
  obtain ⟨a,b,c,n,f,h⟩ := lmsw56a B v D g
  refine ⟨D.m3.project (B.axioms.basic.checkFragment D.full).toGroundBase g,
    ⟨B.prep_rank v D.m2,?_⟩,k,(second_stage B v D g).2.2,y,prep_universal B v D g,
    ⟨a,b,c,n⟩,f,(first_faces B v D g).2,h⟩
  intro Z m d
  obtain ⟨p,_,l⟩ := prep_fusion B v D.m2 m d
  exact ⟨_,l⟩

def PlainOutcome (N a b c : ZFSet.{u}) :=
  DisplayLow N a b c ∧ NoBinaryHost N b a ∧ ¬ ∃ D, RealSquare N D

structure ThreeEndings (A : Continuation C τ r) : Prop where
  closed : ClosedIn C.graph
  chain : Chain C.graph b
  signs : LowerSigns P.locked c b O H
  name : τ ∈ M ∧ HereditaryName C.graph τ
  roster : Roster M b (records M b) r
  intermediate : ∀ G, Generic C.graph G →
    NoCollapse C.graph G b ∧ GraphUniversal (extension C.graph G) b (val C.graph G C.host) ∧
      UniversalSquare (extension C.graph G) b (val C.graph G τ)
  positive : ∀ G, Generic A.full G → CodedSigmaOutcome (extension A.full G) a b c
  cohen : ∀ I, Generic C.full I → AbstractOutcome (extension C.full I) a b c
  plain : ∀ K, Generic P.full K → PlainOutcome (extension P.full K) a b c

include B v s in
theorem three_endings :
    ∃ τ r, ∃ A : Continuation C τ r, ThreeEndings A := by
  have l : LowerSigns P.locked c b O H := s.down B v
  have k := graph_chain B v s
  have m := stage_closed B v C l
  obtain ⟨p,f,τ,tm,tn,u,r,y,A,_⟩ :=
    shared_comparison B v C l k (fun _ g => actual_graph B v s g)
  refine ⟨τ,r,A,m,k,l,⟨tm,tn⟩,y,?_,?_,f,p⟩
  · intro G g
    have j := actual_graph B v s g
    exact ⟨j.1,j.2,u G g⟩
  intro G g
  exact coded_ending B v s A g tm tn y (u _ (A.above.generic B.space g))

end IU1634.Internal
