import RelayLocalAccept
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

def Prior (V : ZFCModel.{0}) (X : V.obj) (G : Set V.obj) (p x : V.obj) :=
  ∀ t, V.mem t X → Bank13B2.Prefix V p x t → t ∈ G

def twinValues (V : ZFCModel.{0}) (F B x z v w : V.obj) :=
  ∀ y, readsBefore V F x v y ↔ readsBefore V B z w y

def copiesAt (e : Inclusion V E) (X f p q : V.obj) (F B : E.obj) (G : Set V.obj) :=
  ∀ x v z w, V.atPair p x v → V.atPair f x z → V.atPair q z w → Prior V X G p x →
    twinValues E F B (e.j x) (e.j z) (e.j v) (e.j w)

def coversSlots (V : ZFCModel.{0}) (f p q : V.obj) :=
  ∀ x v z, V.atPair p x v → V.atPair f x z → support V q z

def passive (e : Inclusion V E) (f p : V.obj) (F : E.obj) :=
  ∀ x v, V.atPair p x v → ¬ support V f x → answersAt E F F (e.j x) (e.j x) (e.j v)

variable {F' B' : E.obj}

theorem Actual.slot (tr : Actual e X i F' G) (m : p ∈ G) (r : V.atPair p a v) :
    answersAt E F' F' (e.j a) (e.j a) (e.j v) :=
  (tr.test _ (tr.sub _ m)).mpr m _ _ ((e.graph _ _ _).mpr r)

theorem Traced.copy_in (tr : Traced e X f i B' F' G) (b : Actual e Y j B' I)
    (m : V.mem p X) (u : q ∈ I) (k : coversSlots V f p q)
    (c : copiesAt e X f p q F' B' G) : p ∈ G := by
  apply tr.enter m
  intro x v z r a pr
  obtain ⟨w,t⟩ := k _ _ _ r a
  obtain ⟨y,l,n⟩ := b.slot u t
  exact ⟨y,(c _ _ _ _ r a t pr _).mpr l,n⟩

theorem Actual.copy_in (tr : Actual e X i F' G) (b : Traced e Y g j F' B' I)
    (m : V.mem p X) (u : q ∈ I) (k : coversSlots V f p q)
    (c : copiesAt e X f p q F' B' G)
    (r₀ : ∀ x z, V.atPair f x z → V.atPair g z x) (p₀ : passive e f p F') : p ∈ G := by
  apply tr.enter m
  intro x v r pr
  by_cases t : support V f x
  · obtain ⟨z,a⟩ := t
    obtain ⟨w,l⟩ := k _ _ _ r a
    obtain ⟨y,d,n⟩ := b.answer u l (r₀ _ _ a)
    exact ⟨y,(c _ _ _ _ r a l pr _).mpr d,n⟩
  exact p₀ _ _ r t

end IU13B2.Dyadic.InternalTree.Loom
