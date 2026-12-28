import RelayLedgerPrefix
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

def fetchParam (mode : Bool) (V : ZFCModel.{0}) (F t z : V.obj) :=
  if mode then ∃ a v, t = V.ordered a v ∧ readsBefore V F a v z else t = z

def packets (V : ZFCModel.{0}) (X f p : V.obj) := V.ordered X (V.ordered f p)

def slotRequest (mode : Bool) (V : ZFCModel.{0}) (b y : V.obj) :=
  ∃ F t k X f p u z a v H,
    b = V.ordered u k ∧ u = V.ordered F t ∧ fetchParam mode V F t z ∧
    z = packets V X f p ∧ V.atPair f a k ∧ V.atPair p a v ∧ V.sub H X ∧
    followsTo V X F f H a ∧ readsBefore V H a v y

theorem fetch_fo (mode : Bool) (F t z : Nat) :
    Uniform (fun V s => fetchParam mode V (s F) (s t) (s z)) := by
  cases mode with
  | false => exact eqF t z
  | true =>
    simp only [fetchParam,ite_true]
    repeat first | apply readsBefore_fo | apply SyntaxAll.pairF | apply con | apply exF

theorem packets_fo (X f p z : Nat) :
    Uniform (fun V s => s z = packets V (s X) (s f) (s p)) := by
  have h : Uniform (fun V s => ∃ r, r = V.ordered (s f) (s p) ∧ s z = V.ordered (s X) r) := by
    packetFO
  exact SyntaxAll.change h fun _ _ => ⟨fun ⟨_,rfl,k⟩ => k,fun k => ⟨_,rfl,k⟩⟩

theorem request_fo (mode : Bool) : Parametric (slotRequest mode) := by
  unfold Parametric slotRequest
  repeat first | apply followsTo_fo | apply packets_fo | apply fetch_fo | apply readsBefore_fo | apply SyntaxAll.entryF | apply SyntaxAll.pairF | apply subF | apply exF | apply con

theorem fetch_unique {mode : Bool} (u : fetchParam mode V F t x)
    (v : fetchParam mode V F t y) : x = y := by
  cases mode with
  | false => exact Eq.trans (Eq.symm (show t = x from u)) v
  | true =>
    simp only [fetchParam,ite_true] at u v
    obtain ⟨a,b,rfl,c⟩ := u
    obtain ⟨_,_,j,d⟩ := v
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) j
    obtain ⟨Q,m⟩ := cut_exists V F a
    exact ((readsBefore.only m).mp c).symm.trans ((readsBefore.only m).mp d)

theorem request_in {mode : Bool} (u : fetchParam mode V F t (packets V X f p))
    (j : V.atPair f a k) (r : V.atPair p a v) (m : V.sub H X) (c : followsTo V X F f H a)
    (l : readsBefore V H a v y) :
    slotRequest mode V (V.ordered (V.ordered F t) k) y :=
  ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,u,rfl,j,r,m,c,l⟩

end IU13B2.Dyadic.InternalTree.Loom
