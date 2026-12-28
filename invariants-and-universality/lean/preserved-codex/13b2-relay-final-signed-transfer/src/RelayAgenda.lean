import RelayGraphEvents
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

def boundedRows (V : ZFCModel.{0}) (A X N : V.obj) :=
  ∀ z, V.mem z N → ∃ p t, V.mem p A ∧ V.mem t X ∧ z = V.ordered p t

theorem boundedRows.pair (h : boundedRows V A X N) (m : V.atPair N p t) :
    V.mem p A ∧ V.mem t X := by
  obtain ⟨_,_,i,j,k⟩ := h _ m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
  exact ⟨i,j⟩

theorem boundedRows.cut (h : boundedRows V A X N) (G : Set V.obj) :
    projectedHit V N (segment V G X) = projectedHit V N G := by
  ext x
  exact ⟨fun ⟨_,m,i⟩ => ⟨_,m.1,i⟩,fun ⟨_,m,i⟩ => ⟨_,⟨m,(h.pair i).2⟩,i⟩⟩

def followsRow (V : ZFCModel.{0}) (a N F : V.obj) (G : Set V.obj) :=
  ∀ p ∈ projectedHit V F G, ∀ x, Bank13B2.Prefix V p a x → x ∈ projectedHit V N G

def agenda (V : ZFCModel.{0}) (P A F : V.obj) (G : Set V.obj) :=
  ∃ p, V.mem p P ∧ V.mem p A ∧ p ∈ projectedHit V F G ∧
    ∀ q ∈ projectedHit V F G, q = p

def current (V : ZFCModel.{0}) (P L A a Q N F : V.obj) (G : Set V.obj) :=
  LocalFilter V Q L A (projectedHit V N G) ∧ agenda V P A F G ∧ followsRow V a N F G

def agrees (V : ZFCModel.{0}) (Q N K : V.obj) (G : Set V.obj) :=
  ∀ p, V.mem p Q → (p ∈ projectedHit V K G ↔ p ∈ projectedHit V N G)

theorem event_same (V : ZFCModel.{0}) (i j : Nat) :
    eventCode V (fun _ s => s i = s j) :=
  event_static V _ (fun ι => D.equal V (ι i) (ι j))

theorem event_current (V : ZFCModel.{0}) (P L A a Q N F : Nat) :
    eventCode V (fun G s => current V (s P) (s L) (s A) (s a) (s Q) (s N) (s F) G) := by
  unfold current agenda followsRow
  repeat first | apply event_filter | apply event_signal | apply event_mem | apply event_same | apply event_prefix | apply event_and | apply event_all | apply event_imp | apply event_ex

theorem event_agree (V : ZFCModel.{0}) (Q N K : Nat) :
    eventCode V (fun G s => agrees V (s Q) (s N) (s K) G) := by
  unfold agrees
  repeat first | apply event_signal | apply event_mem | apply event_iff | apply event_all | apply event_imp

end IU13B2.Dyadic.InternalTree.Loom
