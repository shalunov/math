import B2MoveStock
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

variable {I : V.obj → Prop}

theorem carriesGames.all_strategies (w : carriesGames V I Q H) (f : V.obj)
    (m : V.Map f (C V) (C V)) : I f := by
  apply w.all_games
  intro t e
  obtain ⟨x,d,q⟩ := m.1 _ e
  exact ⟨x,_,d,(m.2 x d).1,q⟩

theorem carriesGames.winners (w : carriesGames V I Q H) (R : V.obj) :
    won V R ↔
      (∃ s, I s ∧ leadPlay V s ∧ ∀ y, I y → V.mem y (C V) → V.atPair R (V.app s y) y) ∨
      ∃ s, I s ∧ replyPlay V s ∧ ∀ x, I x → V.mem x (C V) → ¬V.atPair R x (V.app s x) := by
  constructor
  · rintro (⟨s,t,p⟩|⟨s,t,p⟩)
    · exact .inl ⟨s,w.all_strategies s t.1,t,fun _ _ a => p _ a⟩
    exact .inr ⟨s,w.all_strategies s t.1,t,fun _ _ a => p _ a⟩
  rintro (⟨s,_,t,p⟩|⟨s,_,t,p⟩)
  · exact .inl ⟨s,t,fun _ a => p _ (w.all_reals _ a) a⟩
  exact .inr ⟨s,t,fun _ a => p _ (w.all_reals _ a) a⟩

def payoffInput (V : ZFCModel.{0}) (I : V.obj → Prop) (Q π A f k R : V.obj) (b : Prop) :=
  V.Rel (C V) (C V) R (comparisonGame V π A f k b) ∧ I R ∧ deltaTwoPair V R ∧
  ∀ τ, Grid V τ → projectedInside V I τ Q (V.atPair R) ∧
    projectedInside V I τ Q (fun x y => ¬V.atPair R x y)

theorem carriesGames.payoff (w : carriesGames V I Q H) (d : Grid V π)
    (h : mountedSigns V A) (l : BorelMap V f) (r : BorelMap V k) (b : Prop) :
    ∃ R, payoffInput V I Q π A f k R b := by
  obtain ⟨R,m⟩ := comparisonGame.code π A l r b
  have δ := comparisonGame.delta d h l r m
  exact ⟨R,m,w.all_games m.1,δ,fun τ q =>
    ⟨(w.sigma_iff τ _).mp (δ τ q).1,(w.sigma_iff τ _).mp (δ τ q).2⟩⟩

theorem carriesGames.both (w : carriesGames V I Q H) (d : Grid V π) (h : mountedSigns V A) :
    ∃ f k R P, splitChart V π f k ∧ ContinuousBits V f ∧ ContinuousBits V k ∧ I f ∧ I k ∧
      payoffInput V I Q π A f k R True ∧ payoffInput V I Q π A f k P False := by
  obtain ⟨f,k,c,m,n⟩ := projection_charts d
  obtain ⟨R,p⟩ := w.payoff d h c.1 c.2.1 True
  obtain ⟨P,q⟩ := w.payoff d h c.1 c.2.1 False
  exact ⟨f,k,R,P,c,m,n,w.all_strategies _ m.1,w.all_strategies _ n.1,p,q⟩

end IU13B2.Dyadic.InternalTree.Loom
