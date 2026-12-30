import RelayImageConsequences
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

def uniformWord (V : ZFCModel.{0}) (c f k b : V.obj) :=
  ∀ x y u v, V.mem x c → V.mem y c → V.atPair f x u → V.atPair f y v →
    MatchesWord V x y b → MatchesWord V u v k

theorem continuous_word (p : ContinuousBits V f) :
    ∀ k, V.mem k V.omega → ∃ b, V.mem b V.omega ∧ uniformWord V (C V) f k b := by
  refine V.induct (push V.omega (push (C V) (V.env f)))
    (fun s => ∃ b, V.mem b (s 1) ∧ uniformWord V (s 2) (s 3) (s 0) b)
    (by unfold uniformWord MatchesWord; int16410) ?_ ?_
  · exact ⟨_,V.laws.infinity.1.1,fun _ _ _ _ _ _ _ _ _ _ i => (V.laws.empty_spec _ i).elim⟩
  rintro k i ⟨b,m,t⟩
  change V.mem b V.omega at m
  change uniformWord V (C V) f k b at t
  obtain ⟨l,q,r⟩ := p.2 _ i
  obtain ⟨u,v,s,w⟩ := InternalTree.larger m q
  refine ⟨u,v,?_⟩
  change uniformWord V (C V) f (V.succ k) u
  intro x y a b' h j h₁ h₂ e n n₀
  rcases (V.mem_succ _ _).mp n₀ with z|rfl
  · exact t _ _ _ _ h j h₁ h₂ (InternalTree.shrink e s) _ z
  rw [←map_at p.1 h₁,←map_at p.1 h₂]
  exact r _ _ h j (InternalTree.shrink e w)

def planeChart (V : ZFCModel.{0}) (X f g w : V.obj) :=
  V.Map w (C V) X ∧ ∀ x, V.mem x (C V) → V.app w x = V.ordered (V.app f x) (V.app g x)

theorem planeChart.exists (p : V.Product (C V) (C V) X)
    (a : ContinuousBits V f) (b : ContinuousBits V g) : ∃ w, planeChart V X f g w := by
  obtain ⟨_,r⟩ := V.relate (C V) X (push f (V.env g)) (fun s =>
    ∃ y z, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) (s 0) z ∧ s 1 = V.ordered y z)
    (by int16410)
  change V.Rel (C V) X _ (fun x v => ∃ y z, V.atPair f x y ∧ V.atPair g x z ∧ v = V.ordered y z) at r
  obtain ⟨_,m,k⟩ := select r fun _ i =>
    ⟨_,(product_entry p _ _).mpr ⟨(a.1.2 _ i).1,(b.1.2 _ i).1⟩,_,_,(a.1.2 _ i).2,(b.1.2 _ i).2,rfl⟩
  refine ⟨_,m,?_⟩
  intro x i
  obtain ⟨_,_,y,z,v⟩ := k _ i
  rwa [map_at a.1 y,map_at b.1 z]

theorem planeChart.continuous (c : planeChart V X f g w) (a : ContinuousBits V f)
    (b : ContinuousBits V g) (h : planeOpen V X A) (r : Pulls V (C V) w A B) : COpen V B := by
  have p := (pulls_iff c.1).mp r
  refine ⟨fun _ i => ((p _).mp i).1,?_⟩
  intro x j
  obtain ⟨i,z⟩ := (p _).mp j
  rw [c.2 _ i] at z
  obtain ⟨k,m,t⟩ := h.2 _ _ z
  obtain ⟨l,u,d⟩ := continuous_word a k m
  obtain ⟨l',u',d'⟩ := continuous_word b k m
  obtain ⟨n,o,q,q'⟩ := InternalTree.larger u u'
  refine ⟨n,o,?_⟩
  intro y v e
  apply (p y).mpr
  rw [c.2 _ v]
  exact ⟨v,t _ _ (a.1.2 _ v).1 (b.1.2 _ v).1
    (d _ _ _ _ i v (a.1.2 _ i).2 (a.1.2 _ v).2 (InternalTree.shrink e q))
    (d' _ _ _ _ i v (b.1.2 _ i).2 (b.1.2 _ v).2 (InternalTree.shrink e q'))⟩

end IU13B2.Dyadic.InternalTree.Loom
