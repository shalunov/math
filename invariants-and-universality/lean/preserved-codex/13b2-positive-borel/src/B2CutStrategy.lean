import B2AllMarks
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

variable {I : V.obj → Prop}

def internalVictory (V : ZFCModel.{0}) (I : V.obj → Prop) (R : V.obj) :=
  (∃ s, I s ∧ leadPlay V s ∧ ∀ y, I y → V.mem y (C V) → V.atPair R (V.app s y) y) ∨
    ∃ s, I s ∧ replyPlay V s ∧ ∀ x, I x → V.mem x (C V) → ¬V.atPair R x (V.app s x)

theorem jointPlayers.wins (j : jointPlayers V I Q H π A f k R N) :
    (internalVictory V I R ∧ internalVictory V I N) ↔ won V R ∧ won V N :=
  and_congr (j.stock.won j.pairs R).symm (j.stock.won j.pairs N).symm

theorem iteratedMark.games {A γ Q H π X : (extension M g).obj} {J : V.obj → Prop}
    (p : iteratedMark M g A γ B α β T k J Q H)
    (d : Grid (extension M g) π) (x : mountedSigns (extension M g) X) :
    samePair (extension M g) (sharpMarkedGenericImage M g B) (checkedTail M g J k)
      (packetValue M g T) Q H π X := by
  let E := extension M g
  obtain ⟨_,_,⟨_,v,w⟩,_⟩ := p.syntaxData
  obtain ⟨f,l,R,N,s,a,b,_,_,u,r⟩ := w.both d x
  refine ⟨f,l,R,N,⟨stock_parts w.inner.transitive w.bank,w.realPairs,s,a,b,u,r⟩,?_⟩
  intro i j
  obtain ⟨Z,m,_⟩ := p.image.cuts i j
  have n := stock_parts (J := fun z => E.mem z Z) (V := E)
    (fun _ _ q t => m.1 _ q _ t) (m.2.1 _ v)
  exact ⟨Z,m,n,w.realPairs,s,a,b,u.early w n m.2.2.2,r.early w n m.2.2.2⟩

def missedInside (V : ZFCModel.{0}) (I : V.obj → Prop) (Q H π X f k R N : V.obj) :=
  jointPlayers V I Q H π X f k R N ∧
  (¬internalVictory V I R ∨ ¬internalVictory V I N)

theorem jointPlayers.miss (j : jointPlayers V I Q H π A f k R N)
    (n : ¬won V R ∨ ¬won V N) : missedInside V I Q H π A f k R N := by
  refine ⟨j,?_⟩
  rcases n with l|r
  · exact .inl fun v => l ((j.stock.won j.pairs R).mpr v)
  exact .inr fun v => r ((j.stock.won j.pairs N).mpr v)

end IU13B2.Dyadic.InternalTree.Loom
