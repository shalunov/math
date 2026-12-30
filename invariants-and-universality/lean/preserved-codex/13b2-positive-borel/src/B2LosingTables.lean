import B2WinnerBoundary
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

/-- The hypotheses of a native determinacy argument on one exact
payoff if its signed pair failed. All table quantifiers are internal. -/
structure noTable (V : ZFCModel.{0}) (R : V.obj) : Prop where
  input : signedPayoff V R
  signs : bothProjections V R
  failure : ¬won V R
  lead : ∀ T, ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧
    playsTable V false T y x ∧ ¬V.atPair R x y
  reply : ∀ T, ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧
    playsTable V true T x y ∧ V.atPair R x y

theorem noTable.inEveryCut (u : noTable V R) {I : V.obj → Prop}
    (h : readsStock V I Q H) :
    (∀ T, I T → ∃ x y, I x ∧ I y ∧ V.mem x (C V) ∧ V.mem y (C V) ∧
      playsIn V I false T y x ∧ ¬V.atPair R x y) ∧
    (∀ T, I T → ∃ x y, I x ∧ I y ∧ V.mem x (C V) ∧ V.mem y (C V) ∧
      playsIn V I true T x y ∧ V.atPair R x y) := by
  constructor
  · intro T _
    obtain ⟨x,y,i,j,k,l⟩ := u.lead T
    exact ⟨x,y,h.reals _ i,h.reals _ j,i,j,(h.history j).mpr k,l⟩
  intro T _
  obtain ⟨x,y,i,j,k,l⟩ := u.reply T
  exact ⟨x,y,h.reals _ i,h.reals _ j,i,j,(h.history i).mpr k,l⟩

theorem signedPayoff.no_table (d : signedPayoff V R) (n : ¬won V R) : noTable V R :=
  ⟨d,d.onRegisters,n,(exact_counterplays n).1,(exact_counterplays n).2⟩

theorem undecidedFinal.games (h : undecidedFinal M g) :
    let E := extension M g
    ∃ X π f l R N, finalPair M g X π f l R N ∧ signedPayoff E R ∧ signedPayoff E N ∧
      bothProjections E R ∧ bothProjections E N ∧ (noTable E R ∨ noTable E N) := by
  obtain ⟨X,π,f,l,R,N,_,_,_,_,_,p,r,n,a,b,c⟩ := h
  exact ⟨X,π,f,l,R,N,p,r,n,a,b,c.imp r.no_table n.no_table⟩

end IU13B2.Dyadic.InternalTree.Loom
