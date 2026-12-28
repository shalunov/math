import RelayBindList
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}


structure GateRoute (V : ZFCModel.{0}) (P L U B R Z S δ π g : V.obj) : Prop where
  plan : V.Map π V.omega U
  data : ∃ A, V.Map g V.omega A
  total : ∀ n, V.mem n V.omega → ∃ i b N F, cell V g n i b N F
  sound : ∀ n i b N F, V.mem n V.omega → cell V g n i b N F → gate V V.omega P L U B R Z S δ i b N F
  move : ∀ n i b N F, V.mem n V.omega → cell V g n i b N F →
    ∃ j q K H, cell V g (V.succ n) j q K H ∧ gateStep V P L B R i b N F j q K H ∧
      punctual V P L B R δ (V.app π n) j q H

theorem Serving.drive [Countable V.obj] (v : Serving V U J B R)
    (it : Iteration V P L T D₀) (o : V.Ordinal δ) (sub : V.sub δ J) (a : V.sub δ V.omegaTwo)
    (e : travels V V.omega P L U B R Z S δ)
    (m : V.Map π V.omega U) (s : gate V V.omega P L U B R Z S δ i b N F) :
    ∃ g, GateRoute V P L U B R Z S δ π g ∧ cell V g V.empty i b N F := by
  obtain ⟨A,h⟩ := gate_pool V P L U B R Z S δ
  obtain ⟨_,u⟩ := V.relate A A (push P (push L (push B (push R (push δ (V.env π))))))
    (fun t => gatePair V (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 0) (t 1)) (by apply dGatePair)
  change V.Rel A A _ (gatePair V P L B R δ π) at u
  obtain ⟨l,c,r⟩ := select u (by
    intro x y
    obtain ⟨n,_,_,_,_,k,i₀,t⟩ := (h _).mp y
    obtain ⟨j,q,K,H,k₀,k₁,k₂⟩ := v.move it o sub a e t (m.2 _ i₀).1
    let y₀ := V.ordered (V.succ n) (V.ordered j (V.ordered q (V.ordered K H)))
    have b₀ : tuple5 V y₀ (V.succ n) j q K H := ⟨_,⟨_,_,rfl,rfl,rfl⟩,rfl⟩
    exact ⟨_,(h _).mpr ⟨_,_,_,_,_,b₀,V.laws.infinity.1.2 _ i₀,k₀⟩,
      _,_,_,_,_,_,_,_,_,_,_,k,b₀,rfl,(m.2 _ i₀).2,k₁,k₂⟩)
  let x := V.ordered V.empty (V.ordered i (V.ordered b (V.ordered N F)))
  have y : tuple5 V x V.empty i b N F := ⟨_,⟨_,_,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨g,w,d⟩ := V.iterate c ((h x).mpr ⟨_,_,_,_,_,y,V.laws.infinity.1.1,s⟩)
  have move : ∀ n i b N F, V.mem n V.omega → cell V g n i b N F →
      ∃ j q K H, cell V g (V.succ n) j q K H ∧ gateStep V P L B R i b N F j q K H ∧
        punctual V P L B R δ (V.app π n) j q H := by
    rintro n i b N F n₀ ⟨x,k,y⟩
    have b' : gatePair V P L B R δ π x (V.app g (V.succ n)) := by
      rw [V.run_eval c w d _ n₀,←map_at w k]
      exact r _ (w.2 _ n₀).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,v',t,rfl,i',j',l'⟩ := b'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_unique y v'
    rw [map_at m i']
    exact ⟨_,_,_,_,⟨_,(w.2 _ (V.laws.infinity.1.2 _ n₀)).2,t⟩,j',l'⟩
  refine ⟨g,⟨m,⟨_,w⟩,?_,?_,move⟩,_,d.1,y⟩
  · refine V.induct (V.env g) (fun t => ∃ i b N F, cell V (t 1) (t 0) i b N F)
      (by unfold cell tuple5 Rise.Record; int16410) ⟨_,_,_,_,_,d.1,y⟩ ?_
    rintro n n₀ ⟨_,_,_,_,b'⟩
    obtain ⟨_,_,_,_,t,_⟩ := move _ _ _ _ _ n₀ b'
    exact ⟨_,_,_,_,t⟩
  rintro n i b N F n₀ ⟨x,k,y⟩
  obtain ⟨_,_,_,_,_,t,_,a'⟩ := (h _).mp (w.2 _ n₀).1
  rw [map_at w k] at t
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_unique y t
  exact a'

end IU13B2.Dyadic.InternalTree.Loom
