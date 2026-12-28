import RelayRadarPair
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

def obliges (O O' : IU11121.Forcing.Order V.toSets)
    (liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj) (p q : V.obj) :=
  O.valid p ∧ O'.valid q ∧ ∀ {B}, ∀ b : Generic O' B, p ∈ liftTo b → q ∈ B

def enters (O O' : IU11121.Forcing.Order V.toSets)
    (liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj) (q p : V.obj) :=
  O'.valid q ∧ O.valid p ∧ ∀ {B}, ∀ b : Generic O' B, q ∈ B → p ∈ liftTo b

structure Switch (O O' : IU11121.Forcing.Order V.toSets)
    (liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj)
    (goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj) : Prop where
  non : ∃ p, O.valid p
  forward : ∀ {B}, ∀ b : Generic O' B, ∀ p ∈ liftTo b, O.valid p ∧
    ∀ r, Refines O p r → r ∈ liftTo b
  backward : ∀ {G}, ∀ g : Generic O G, ∀ q ∈ goBack g, ∀ s, Refines O' q s → s ∈ goBack g
  exact : ∀ p, O.valid p → ∃ q, O'.valid q ∧
    (∀ {B}, ∀ b : Generic O' B, p ∈ liftTo b ↔ q ∈ B) ∧
    ∀ {G}, ∀ g : Generic O G, p ∈ G ↔ q ∈ goBack g
  covers : ∀ q, O'.valid q → ∃ p, O.valid p ∧
    (∀ {B}, ∀ b : Generic O' B, p ∈ liftTo b → q ∈ B) ∧
    ∀ {G}, ∀ g : Generic O G, p ∈ G → q ∈ goBack g

def pullbackBy (O O' : IU11121.Forcing.Order V.toSets)
    (liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj) (G : Set V.obj) : Set V.obj :=
  {q | ∃ p ∈ G, obliges O O' liftTo p q}

theorem Switch.validHit [Countable V.obj] (d : Switch O O' liftTo goBack)
    (i : O.valid p) : ∃ B, ∃ b : Generic O' B, p ∈ liftTo b := by
  obtain ⟨q,h,e,_⟩ := d.exact _ i
  obtain ⟨B,b,y⟩ := generate O' h
  exact ⟨_,b,(e b).mpr y⟩

theorem Switch.compatible [Countable V.obj] (d : Switch O O' liftTo goBack)
    (b : Generic O' I) (m : p ∈ liftTo b) (n : r ∈ liftTo b) : jointly O p r := by
  obtain ⟨q,_,f,t⟩ := d.exact _ (d.forward b _ m).1
  obtain ⟨s,_,a,v⟩ := d.exact _ (d.forward b _ n).1
  obtain ⟨z,i,j,k⟩ := b.directed _ ((f b).mp m) _ ((a b).mp n)
  obtain ⟨x,r₀,_,y⟩ := d.covers _ (b.valid _ i)
  obtain ⟨G,g,w⟩ := generate O r₀
  have u := y g w
  obtain ⟨_,_,l,h⟩ := g.directed _ ((t g).mpr (d.backward g z u _ j))
    _ ((v g).mpr (d.backward g z u _ k))
  exact ⟨_,l,h⟩

end IU13B2.Dyadic.InternalTree.Loom
