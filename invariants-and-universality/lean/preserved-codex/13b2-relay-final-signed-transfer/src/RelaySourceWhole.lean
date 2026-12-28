import RelaySourceTransfer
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

def RoundTrip (M : Presentation O) (M' : Presentation O') (f g i j : V.obj) :=
  ∀ {I}, ∀ b : Generic O' I,
    ∃ y : Generic O (recoverAt M M' f i b), recoverAt M' M g j y = I

def TwoWays (M : Presentation O) (M' : Presentation O') (f g i j : V.obj) :=
  RoundTrip M M' f g i j ∧ RoundTrip M' M g f j i

theorem Switch.two_ways [Countable V.obj]
    (d : Switch O O' (recoverAt M M' f i) (recoverAt M' M g j))
    (o : V.Ordinal i) (h : ∀ p, V.mem p M.carrier → early V p i)
    (act : ∀ {I}, ∀ b : Generic O' I, Actual (checkInclusion M' b) M'.carrier j (filterObj M' b) I)
    (r : ∀ x, V.mem x j → ∃ z, V.atPair g x z ∧ V.atPair f z x)
    (a : ∀ {I}, ∀ b : Generic O' I, ∀ n : Generic O (recoverAt M M' f i b),
      ∀ x, V.mem x j → ∃ Q, Cut V M'.carrier x Q ∧
        segment V (recoverAt M' M g j n) Q = segment V I Q) :
    TwoWays M M' f g i j := by
  obtain ⟨R,m⟩ := record_indicates M M' f i
  obtain ⟨R',m'⟩ := record_indicates M' M g j
  obtain ⟨T,k⟩ := m.enters_code
  obtain ⟨A,u⟩ := m.obliges_code
  have t : RoundTrip M M' f g i j := by
    intro I b
    have l := d.out_generic M M' k b
    obtain ⟨v,w⟩ := d.revealed (M' := M') m b
    exact ⟨l,d.return_equal (M := M) m' b l (reverse_inside M M' l b rfl w v o h (act b) r (a b l))⟩
  refine ⟨t,?_⟩
  intro G n
  have b := d.in_generic M M' u n
  have l := (d.inverse M M' k u).1 n
  have step {J Y : Set V.obj} (b₀ : Generic O' J) (w : Generic O Y)
      (eq : recoverAt M M' f i b₀ = Y) :
      ∃ s : Generic O' (recoverAt M' M g j w), recoverAt M M' f i s = Y := by
    subst Y
    obtain ⟨_,z⟩ := t b₀
    rw [z]
    exact ⟨b₀,rfl⟩
  exact step b n l

end IU13B2.Dyadic.InternalTree.Loom
