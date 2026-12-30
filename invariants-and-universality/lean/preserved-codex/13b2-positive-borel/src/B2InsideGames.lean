import B2InsideGameCut
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open StemCode Rise
variable {π A U D H L R Q K Z P F : V.obj}

structure jointPlayers (V : ZFCModel.{0}) (I : V.obj → Prop) (Q H π A f k R N : V.obj) : Prop where
  stock : readsStock V I Q H
  pairs : V.Product (C V) (C V) Q
  chart : splitChart V π f k
  left : ContinuousBits V f
  right : ContinuousBits V k
  positive : payoffInput V I Q π A f k R True
  negative : payoffInput V I Q π A f k N False

theorem preservedInput.both {A γ Q H π X : (extension M g).obj} {J : V.obj → Prop}
    (p : preservedInput M g A γ B α β T k J Q H)
    (d : Grid (extension M g) π) (x : mountedSigns (extension M g) X) :
    let E := extension M g
    let I := sharpMarkedGenericImage M g B
    ∃ f l R N, jointPlayers E I Q H π X f l R N ∧
      ∀ i, checkedTail M g J k i →
        ∃ Z, imageCut E I (packetValue M g T) i Z ∧
          jointPlayers E (fun z => E.mem z Z) Q H π X f l R N := by
  intro E I
  obtain ⟨_,_,p₀,_⟩ := p.syntaxData
  obtain ⟨_,v,w⟩ := p₀
  obtain ⟨f,l,R,N,s,a,b,_,_,u,r⟩ := w.both d x
  refine ⟨f,l,R,N,⟨stock_parts w.inner.transitive w.bank,w.realPairs,s,a,b,u,r⟩,?_⟩
  intro i j
  obtain ⟨Z,m,_⟩ := p.image.cuts i j
  have n := stock_parts (J := fun z => E.mem z Z) (V := E)
    (fun _ _ q t => m.1 _ q _ t) (m.2.1 _ v)
  exact ⟨Z,m,n,w.realPairs,s,a,b,u.early w n m.2.2.2,r.early w n m.2.2.2⟩

theorem preservation_payoff_inputs [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (h : hasMarkedTails V) (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (A γ : (extension M g).obj) (o : (extension M g).Ordinal γ)
    (m : (extension M g).sub A γ) :
    let E := extension M g
    ∃ B α β T k J Q H, preservedInput M g A γ B α β T k J Q H ∧
      ∀ X π, closedTests E X → vertical E X → Grid E π →
        ∃ f l R N, jointPlayers E (sharpMarkedGenericImage M g B) Q H π X f l R N ∧
          ∀ i, checkedTail M g J k i →
            ∃ Z, imageCut E (sharpMarkedGenericImage M g B) (packetValue M g T) i Z ∧
              jointPlayers E (fun z => E.mem z Z) Q H π X f l R N := by
  intro E
  obtain ⟨B,α,β,T,k,J,Q,H,r⟩ := preserve_arbitrary_mark h M g A γ o m
  exact ⟨B,α,β,T,k,J,Q,H,r,fun _ _ t v d => r.both d (closedTests.project sys hc M g t v)⟩

end IU13B2.Dyadic.InternalTree.Loom
