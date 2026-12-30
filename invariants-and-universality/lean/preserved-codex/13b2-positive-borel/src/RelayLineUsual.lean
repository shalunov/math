import RelayLineGrid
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

def orderContinuous (V : ZFCModel.{0}) (Y f : V.obj) :=
  V.Map f Y Y ∧ ∀ A B, orderLineOpen V Y A → Pulls V Y f A B → orderLineOpen V Y B

def orderEvent (V : ZFCModel.{0}) (Y : V.obj) (P : V.obj → Prop) :=
  ∃ U, borelOn V Y (orderLineOpen V Y) U ∧ ∀ x, V.mem x Y → (V.mem x U ↔ P x)

def orderBT (V : ZFCModel.{0}) :=
  ∀ X b Y H, lineModel V X b Y → V.Product Y Y H →
    ∀ A, V.sub A H → (∀ x, V.mem x Y → orderEvent V Y (V.atPair A x)) →
    (∀ f, orderContinuous V Y f → orderEvent V Y (fun x => V.atPair A x (V.app f x))) →
    borelOn V H (orderPlaneOpen V Y H) A

theorem lineContinuous.ordered (h : lineModel V X b Y) (m : lineContinuous V Y b f) :
    orderContinuous V Y f := by
  refine ⟨m.1,?_⟩
  intro A B g t
  have e := (pulls_iff m.1).mp t
  apply h.opens.mp
  refine ⟨fun _ p => ((e _).mp p).1,?_⟩
  intro x a r
  obtain ⟨_,n,u⟩ := m.2 _ (h.opens.mpr g) _ a ((e _).mp r)
  exact ⟨_,n,fun _ q z => (e _).mpr (u _ q z)⟩

theorem orderEvent.line {P : V.obj → Prop} (h : lineModel V X b Y)
    (t : orderEvent V Y P) : lineEvent V Y b P := by
  obtain ⟨A,s,g⟩ := t
  exact ⟨A,⟨s.1,fun _ i e => s.2 _ i (fun _ q => e _ (h.opens.mpr q))⟩,g⟩

theorem closedBT.usual_line (c : closedBT V) : orderBT V := by
  intro X b Y H h u A p q t
  have z := c.line _ _ _ _ h u _ p (fun _ a => (q _ a).line h)
    (fun _ m => (t _ (m.ordered h)).line h)
  exact ⟨p,fun _ i e => z.2 _ i (fun _ r => e _ ((h.plane_opens u).mp r))⟩

end IU13B2.Dyadic.InternalTree.Loom
