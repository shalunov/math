import RelayInternalValueBits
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

theorem Diagram.value_map (b : Diagram V π Y d r) (k : inColumn V d Y U D)
    (t : valueTable V π r D B c) :
    ∃ g, V.Map g U Y ∧ V.Onto g U Y ∧ ∀ i j, V.mem i D → V.mem j V.omega →
      Bit V π c i j → V.app g (V.app d i) = V.app d j := by
  obtain ⟨R,w⟩ := V.relate U Y (push π (push d (V.env c)))
    (fun s => onValue V (s 2) (s 3) (s 4) (s 0) (s 1))
      (by unfold onValue Bit Address; int16410)
  change V.Rel U Y R (onValue V π d c) at w
  obtain ⟨g,h,p⟩ := select w (by
    intro x m
    obtain ⟨i,n,rfl⟩ := b.onto _ (k.1 _ m)
    obtain ⟨j,l,q⟩ := t.total _ ((k.2 _).mpr ⟨n,m⟩)
    exact ⟨_,(b.list.2 _ l).1,_,_,(b.list.2 _ n).2,(b.list.2 _ l).2,q⟩)
  have f (i j) (u : V.mem i D) (v : V.mem j V.omega) (e : Bit V π c i j) :
      V.app g (V.app d i) = V.app d j := by
    obtain ⟨m,n⟩ := (k.2 _).mp u
    obtain ⟨i',j',x,y,z⟩ := p _ n
    have a := (pair_domain b.list x).1
    have q := (pair_domain b.list y).1
    have l := (k.2 _).mpr ⟨a,by rwa [map_at b.list x]⟩
    have c₀ := (b.eq_iff a m).mpr (map_at b.list x)
    exact (map_at b.list y).symm.trans ((b.eq_iff q v).mp (t.functional _ _ _ _ l u q v c₀ z e))
  refine ⟨g,h,?_,f⟩
  intro y m
  obtain ⟨j,n,rfl⟩ := b.onto _ m
  obtain ⟨i,l,q⟩ := t.onto _ n
  exact ⟨_,((k.2 _).mp l).2,f _ _ l n q⟩

end IU13B2.Dyadic.InternalTree.Loom
