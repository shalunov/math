import RelayLedgerRead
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

def tracks (V : ZFCModel.{0}) (B σ F p : V.obj) :=
  ∀ x v z, V.atPair p x v → V.atPair σ x z →
    ∃ y, readsBefore V F x v y ∧ observedAt V B z y

def followsTo (V : ZFCModel.{0}) (X B σ F i : V.obj) :=
  ∀ p, V.mem p X → early V p i → (V.mem p F ↔ tracks V B σ F p)

def agreesTo (V : ZFCModel.{0}) (F H i : V.obj) :=
  ∀ p, early V p i → (V.mem p F ↔ V.mem p H)

theorem tracks_fo (B σ F p : Nat) :
    Uniform (fun V s => tracks V (s B) (s σ) (s F) (s p)) := by
  unfold tracks
  repeat first | apply observedAt_fo | apply readsBefore_fo | apply con | apply toF |
    apply allF | apply exF | apply SyntaxAll.entryF

theorem followsTo_fo (X B σ F i : Nat) :
    Uniform (fun V s => followsTo V (s X) (s B) (s σ) (s F) (s i)) := by
  unfold followsTo early support
  repeat first | apply tracks_fo | apply SyntaxAll.cond | apply toF | apply allF | apply exF | apply SyntaxAll.entryF | apply memF

theorem agreesTo_fo (F H i : Nat) :
    Uniform (fun V s => agreesTo V (s F) (s H) (s i)) := by
  unfold agreesTo early support
  packetFO

theorem agreesTo.read (d : agreesTo V F H i) : readsBefore V F i v y ↔ readsBefore V H i v y := by
  obtain ⟨Q,c⟩ := cut_exists V F i
  have c' : Cut V H i Q := fun p => (c p).trans (and_congr_left (d p))
  exact (readsBefore.only c).trans (readsBefore.only c').symm

theorem tracks_local (g : early V p i) (h : ∀ x, V.mem x i → agreesTo V F H x) :
    tracks V B f F p ↔ tracks V B f H p := by
  unfold tracks
  refine forall_congr' fun x => forall_congr' fun v => forall_congr' fun _ =>
    imp_congr_right fun u => imp_congr_right fun _ => exists_congr fun _ => ?_
  exact and_congr (agreesTo.read (h _ (g _ ⟨v,u⟩))) Iff.rfl

theorem followsTo.before (m : followsTo V X B f F i) (u : V.sub a i) :
    followsTo V X B f F a := fun p k j => m p k fun x e => u x (j x e)

end IU13B2.Dyadic.InternalTree.Loom
