import RelayInternalSound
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

structure Diagram (V : ZFCModel.{0}) (π Y d r : V.obj) : Prop where
  transitive : V.isTrans Y
  list : V.Map d V.omega Y
  onto : V.Onto d V.omega Y
  encoding : V.mem r (C V)
  bit : ∀ i j, V.mem i V.omega → V.mem j V.omega →
    (Bit V π r i j ↔ V.mem (V.app d i) (V.app d j))

theorem make_diagram (g : Grid V π) (t : V.isTrans Y) (m : Count V Y)
    (b : V.mem V.omega Y) : ∃ d r, Diagram V π Y d r := by
  obtain ⟨d,h,w⟩ := onto_of_small m ⟨_,b⟩
  obtain ⟨r,z⟩ := V.cut V.omega (push π (V.env d))
    (fun s => ∃ i j x y, Address V (s 1) i j (s 0) ∧
      V.atPair (s 2) i x ∧ V.atPair (s 2) j y ∧ V.mem x y) (by unfold Address; int16410)
  change ∀ b, V.mem b r ↔ V.mem b V.omega ∧
    ∃ i j x y, Address V π i j b ∧ V.atPair d i x ∧ V.atPair d j y ∧ V.mem x y at z
  refine ⟨d,r,t,h,w,(V.laws.power_spec _ _).mpr (fun _ a => ((z _).mp a).1),?_⟩
  intro i j u v
  constructor
  · rintro ⟨q,k,a⟩
    obtain ⟨_,_,_,_,_,e,c,f,l⟩ := (z q).mp k
    obtain ⟨rfl,rfl⟩ := g.unique a e
    rwa [map_at h c,map_at h f]
  intro e
  obtain ⟨p,k,c⟩ := g.total u v
  exact ⟨p,(z _).mpr ⟨k,_,_,_,_,c,(h.2 _ u).2,(h.2 _ v).2,e⟩,c⟩

def sameEntry (V : ZFCModel.{0}) (π r i j : V.obj) :=
  ∀ k, V.mem k V.omega → (Bit V π r k i ↔ Bit V π r k j)

theorem Diagram.eq_iff (b : Diagram V π Y d r) (u : V.mem i V.omega) (v : V.mem j V.omega) :
    sameEntry V π r i j ↔ V.app d i = V.app d j := by
  constructor
  · intro h
    apply V.laws.ext
    intro x
    have e (t : V.mem x Y) : V.mem x (V.app d i) ↔ V.mem x (V.app d j) := by
      obtain ⟨k,a,rfl⟩ := b.onto x t
      rw [←b.bit _ _ a u,←b.bit _ _ a v]
      exact h _ a
    exact ⟨fun m => (e (b.transitive _ (b.list.2 _ u).1 _ m)).mp m,
      fun m => (e (b.transitive _ (b.list.2 _ v).1 _ m)).mpr m⟩
  intro h k a
  rw [b.bit _ _ a u,b.bit _ _ a v,h]

end IU13B2.Dyadic.InternalTree.Loom
