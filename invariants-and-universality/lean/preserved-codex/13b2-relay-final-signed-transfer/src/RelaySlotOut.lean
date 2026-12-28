import RelaySlotReturn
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

theorem exact_support (h : graphCS V p) (w : early V p i) :
    ∃ S, V.sub S V.omegaTwo ∧ V.sub S i ∧ Count V S ∧ ∀ x, V.mem x S ↔ support V p x := by
  obtain ⟨_,_,B,b,c,u⟩ := h
  obtain ⟨S,s⟩ := V.cut B (V.env p) (fun y => ∃ v, V.atPair (y 1) (y 0) v) (by int16410)
  have r : V.sub S B := fun _ l => ((s _).mp l).1
  exact ⟨S,fun _ l => b _ (r _ l),fun _ l => w _ ((s _).mp l).2,
    ZFCModel.trans (sub_bound r) c,fun x =>
      ⟨fun l => ((s _).mp l).2,fun l => (s _).mpr ⟨u _ l,l⟩⟩⟩

theorem MatchedEnds.outward [Countable V.obj] (d : MatchedEnds V a f i j)
    (sys : System V P L T D₀ φ ψ) (c : Cut V P i Q)
    (g : graphCS V p) (y : early V p j) (θ : Formula) (x : V.obj) :
    ∃ q, V.mem q Q ∧
      (∀ r, support V q r ↔ V.mem r V.omegaTwo ∧ support V p (V.app f r)) ∧
       ∀ r v, V.atPair q r v → slotFamily V P L T V.empty θ x r v := by
  obtain ⟨p',l⟩ := d.toOffset.slots p
  have h (r) : support V p' r ↔ V.mem r V.omegaTwo ∧ support V p (V.app f r) := by
    constructor
    · rintro ⟨v,b⟩
      obtain ⟨b₀,b₁⟩ := (l.2 _ _).mp b
      exact ⟨b₀,_,b₁⟩
    rintro ⟨m,v,b⟩
    exact ⟨v,(l.2 _ _).mpr ⟨m,b⟩⟩
  have b : early V p' i := by
    intro r k
    obtain ⟨m,w⟩ := (h _).mp k
    exact (d.exactSlots _ m).mp (y _ w)
  obtain ⟨S,u,k,v,z⟩ := exact_support (d.toOffset.graph g l) b
  obtain ⟨q,q₀,l₀,w⟩ := slot_condition sys u v θ x
  exact ⟨q,(c _).mpr ⟨q₀,fun _ l₁ => k _ ((l₀ _).mp l₁)⟩,
    fun r => (l₀ _).trans ((z _).trans (h r)),w⟩

end IU13B2.Dyadic.InternalTree.Loom
