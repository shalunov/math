import B2SignedPayoffs
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

def bothProjections (V : ZFCModel.{0}) (R : V.obj) :=
  registerProjection V (V.atPair R) ∧ registerProjection V (fun x y => ¬V.atPair R x y)

theorem finalPair.projected {X π f l R N : (extension M g).obj}
    (p : finalPair M g X π f l R N) (d : Grid (extension M g) π)
    (s : mountedSigns (extension M g) X) :
    let E := extension M g
    signedPayoff E R ∧ signedPayoff E N ∧ bothProjections E R ∧ bothProjections E N := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := p
  obtain ⟨r,n⟩ := j.1.signedPayoffs d s
  exact ⟨r,n,r.onRegisters,n.onRegisters⟩

def undecidedFinal (M : Presentation O) (g : Generic O S) :=
  let E := extension M g
  ∃ X π f l R N,
    (∀ r, E.mem r X → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ r = E.ordered x y) ∧
    vertical E X ∧ closedTests E X ∧ mountedSigns E X ∧ Grid E π ∧
    finalPair M g X π f l R N ∧ signedPayoff E R ∧ signedPayoff E N ∧
    bothProjections E R ∧ bothProjections E N ∧ (¬won E R ∨ ¬won E N)

theorem finalDecisions.otherwise (n : ¬finalDecisions M g) : undecidedFinal M g := by
  by_contra h
  apply n
  intro X a e t s π d f l R N p
  obtain ⟨r,u,b,c⟩ := p.projected d s
  constructor
  · exact Classical.byContradiction fun no =>
      h ⟨X,π,f,l,R,N,a,e,t,s,d,p,r,u,b,c,.inl no⟩
  exact Classical.byContradiction fun no =>
    h ⟨X,π,f,l,R,N,a,e,t,s,d,p,r,u,b,c,.inr no⟩

end IU13B2.Dyadic.InternalTree.Loom
