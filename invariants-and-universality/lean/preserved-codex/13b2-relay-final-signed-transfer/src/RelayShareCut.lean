import RelayPushGeneric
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

theorem pushed_share [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V)
    (g : Generic (internalOrder (cut_order s.it.orderOn s.right)) (segment V G R₀))
    (e : Inclusion V E) {B : E.obj} (v : Visible e B (segment V G R₀)) :
    ∃ z : Generic (tripleOrder W) (rootPush V Q₀ R₀ G), shares W z Q₀ R₀ G e := by
  have z := push_generic s m W g
  have a := root_push_eq s m W g
  rw [a] at v
  obtain ⟨_,l⟩ := root_visible s m z e v
  exact ⟨z,a,factor_tower W z l,pulled_value s m z a⟩

theorem share_cut [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V)
    (c : Cut V P J Q) (j : V.mem J V.omegaOne) (n : V.mem V.empty J)
    (M : Presentation (internalOrder (cut_order s.it.orderOn c)))
    (g : Generic (internalOrder (cut_order s.it.orderOn c)) G) :
    ∃ z : Generic (tripleOrder W) (rootPush V Q₀ R₀ G), shares W z Q₀ R₀ G (checkInclusion M g) := by
  have j' := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ j
  obtain ⟨H,h,t⟩ := extend_cut s.it j' c g
  have b := s.after h
  have u := segment_twice (G := H) s.right c (one_sub (ord_mem V.laws.omegaOne_spec.1.1 j) n)
  rw [t] at u
  rw [← u] at b
  obtain ⟨_,v,_⟩ := segment_object M g R₀
  exact pushed_share s m W b _ v

end IU13B2.Dyadic.InternalTree.Loom
