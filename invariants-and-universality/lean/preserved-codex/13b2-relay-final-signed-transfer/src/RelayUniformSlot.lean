import RelayFirstFace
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

def choosesSlot (V : ZFCModel.{0}) (T a E : V.obj) (θ : Formula) (x p w : V.obj) :=
  V.atPair T p (V.ordered a w) ∧
  (offers V θ E x p w ∨ ¬ ∃ t v, V.atPair E t p ∧ V.atPair T t (V.ordered a v) ∧
      offers V θ E x t v)

theorem dChoosesSlot (V : ZFCModel.{0}) (θ : Formula) (T a E x p w : Nat) :
    V.D (fun s => choosesSlot V (s T) (s a) (s E) θ (s x) (s p) (s w)) := by
  unfold choosesSlot
  apply D.both (Construction.dRow V T a p w)
  apply D.either (dOffer _ _ _ _ _ _)
  apply D.neg; apply D.some; apply D.some
  apply D.both (by int16410)
  apply D.both (Construction.dRow V (T+2) (a+2) 1 0)
  apply dOffer

theorem slot_screen [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (j : V.mem a V.omegaTwo) (c : Cut V P a Q) (e : Rise.Restricted V L Q H)
    (p₀ : V.mem p Q) (θ : Formula) (x : V.obj) :
    ∃ U F, Screen V Q H p U ∧ V.Map F U (Rise.Choices V T) ∧
      ∀ t, V.mem t U → choosesSlot V T a H θ x t (V.app F t) := by
  obtain ⟨R,r⟩ := V.relate Q (Rise.Choices V T) (push T (push a (push H (V.env x))))
    (fun s => choosesSlot V (s 2) (s 3) (s 4) θ (s 5) (s 0) (s 1)) (by apply dChoosesSlot)
  change V.Rel Q (Rise.Choices V T) R (choosesSlot V T a H θ x) at r
  let M : Presentation (internalOrder (cut_order sys.iter.orderOn c)) := ⟨Q,H,fun _ => Iff.rfl,e⟩
  apply select_screen (graph_order M) (fun _ t => ((e _ _).mp t).1) p₀ r
  intro y i _
  by_cases b : ∃ t v, V.atPair H t y ∧ V.atPair T t (V.ordered a v) ∧ offers V θ H x t v
  · obtain ⟨t,v,l,k,h⟩ := b
    exact ⟨t,v,((e _ _).mp l).1,l,Rise.choice_bound k,k,.inl h⟩
  obtain ⟨v,w⟩ := always_active sys j c i
  exact ⟨y,v,i,(graph_order M).refl _ i,Rise.choice_bound w,w,.inr b⟩

end IU13B2.Dyadic.InternalTree.Loom
