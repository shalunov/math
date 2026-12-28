import RelayLevelExchange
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

def copyBank (M : Presentation O) (M' : Presentation O') (f g i j : V.obj) :=
  ∀ p, V.mem p M.carrier → ∃ q, V.mem q M'.carrier ∧ coversSlots V f p q ∧
    twinPair M M' f g i j p q

theorem Exchange.cover (h : Exchange M M' T D S K f g i j)
    (c : copyBank M' M g f j i) (q) (q₀ : O'.valid q) :
    ∃ p, O.valid p ∧
      (∀ {I}, ∀ b : Generic O' I, p ∈ recoverAt M M' f i b → q ∈ I) ∧
      ∀ {G}, ∀ t : Generic O G, p ∈ G → q ∈ recoverAt M' M g j t := by
  have v := (M'.valid _).mpr q₀
  obtain ⟨p,m,d,s⟩ := c q v
  refine ⟨p,(M.valid _).mp m,?_,?_⟩
  · intro I b y
    obtain ⟨F,u⟩ := traced_exists M M' b h.left.ord h.left.earlyOn f
    exact (h.right.sound b).copy_in u v y d (s.2 b F u)
      (fun _ _ l => (h.trans _ _).mpr l) (h.right.old b q v)
  intro G t y
  obtain ⟨B,u⟩ := traced_exists M' M t h.right.ord h.right.earlyOn g
  exact u.copy_in (h.left.sound t) v y d (s.1 t B u)

def strictBank (M : Presentation O) (M' : Presentation O') (f g i j : V.obj) :=
  ∀ p, V.mem p M.carrier → ∃ q, V.mem q M'.carrier ∧ coversSlots V f p q ∧
    twinPair M M' f g i j p q ∧
    ∀ z w, V.atPair q z w → ∃ x v, V.atPair p x v ∧ V.atPair f x z

theorem Exchange.exact (h : Exchange M M' T D S K f g i j)
    (c : strictBank M M' f g i j) (p) (p₀ : O.valid p) :
    ∃ q, O'.valid q ∧
      (∀ {I}, ∀ b : Generic O' I, p ∈ recoverAt M M' f i b ↔ q ∈ I) ∧
      ∀ {G}, ∀ t : Generic O G, p ∈ G ↔ q ∈ recoverAt M' M g j t := by
  have v := (M.valid _).mpr p₀
  obtain ⟨q,m,d,s,n⟩ := c p v
  refine ⟨q,(M'.valid _).mp m,?_,?_⟩
  · intro I b
    obtain ⟨F,u⟩ := traced_exists M M' b h.left.ord h.left.earlyOn f
    exact ⟨fun y => u.copy_out (h.right.sound b) y m n (s.1 b F u),
      fun y => u.copy_in (h.right.sound b) v y d (s.1 b F u)⟩
  intro G t
  obtain ⟨B,u⟩ := traced_exists M' M t h.right.ord h.right.earlyOn g
  exact ⟨fun y => (h.left.sound t).copy_out u y m n (s.2 t B u)
      (fun _ _ _ a b => h.one _ _ _ a ((h.trans _ _).mpr b)),
    fun y => (h.left.sound t).copy_in u v y d (s.2 t B u)
      (fun _ _ l => (h.trans _ _).mp l) (h.left.old t p v)⟩

theorem Exchange.result [Countable V.obj] (h : Exchange M M' T D S K f g i j)
    (h' : Exchange M' M S K T D g f j i)
    (full : ∀ z, V.mem z j → support V g z)
    (a : strictBank M M' f g i j) (b : copyBank M' M g f j i) :
    TwoWays M M' f g i j := by
  have w : Switch O O' (recoverAt M M' f i) (recoverAt M' M g j) :=
    ⟨h.left.non,h.weaker,fun t p m => (h'.weaker t p m).2,h.exact a,h.cover b⟩
  refine w.two_ways h.left.ord h.left.earlyOn h.right.sound ?_ ?_
  · intro x l
    obtain ⟨z,u⟩ := full _ l
    exact ⟨z,u,(h.trans _ _).mpr u⟩
  intro I t n z k
  obtain ⟨x,l⟩ := full _ k
  have x₀ := h'.part _ _ k l
  obtain ⟨_,_,N₁,N₂,m⟩ := h.previous _ _ x₀ ((h.trans _ _).mpr l)
  exact ⟨_,m.toSide.cut,m.loop h.left.ord x₀ h.right.ord k t n⟩

end IU13B2.Dyadic.InternalTree.Loom
