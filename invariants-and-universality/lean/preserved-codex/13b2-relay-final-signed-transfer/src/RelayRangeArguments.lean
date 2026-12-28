import RelayRangeAtoms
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

theorem liftable.probe (l : List Formula) (β : Prop)
    (z x y r D P L B c H i : Nat) (κ : Fin 24 → Nat) :
    liftable (fun V _ π s => realProbe V l π (s z) (s x) (s y) β
      (s r) (s D) (s P) (s L) (s B) (s c) (s H) (s i) (s ∘ κ)) :=
  localTest (fun V => record_window V l β 1 (z+2) (x+2) (y+2) (r+2) (D+2)
    (P+2) (L+2) (B+2) (c+2) (H+2) (i+2) (fun j => κ j+2))
    (fun _ _ e _ _ _ _ s => oldProbe e l _ _ _ _ β _ _ _ _ _ _ _ _ (s ∘ κ))

theorem liftable.gridMatch (r H p : Nat) :
    liftable (fun V _ π s => Loom.gridMatch V π (s r) (s H) (s p)) :=
  localTest (fun V => Recordable.gridMatch V 1 (r+2) (H+2) (p+2))
    (fun _ _ e _ _ _ _ _ => oldGridMatch e _ _ _ _)

theorem liftable.pair (z x y : Nat) :
    liftable (fun V _ π s => pairReal V π (s z) (s x) (s y)) :=
  localTest (fun V => Recordable.pairReal V 1 (z+2) (x+2) (y+2))
    (fun _ _ e _ _ _ m _ => oldPairReal e m _ _ _)

theorem liftable.fixed (β : Prop) : liftable (fun _ _ _ _ => β) := by
  by_cases b : β
  · exact liftable.trivial.congr (fun _ _ _ _ => iff_true_intro b |>.symm)
  exact liftable.bot.congr (fun _ _ _ _ => iff_false_intro b |>.symm)

theorem liftable.graph (x y : Nat) : liftable (fun V A _ s => V.atPair A (s x) (s y)) := by
  refine ⟨fun V => Recordable.atPair V 0 (x+2) (y+2),fun _ _ _ _ _ _ =>
    closedOften.constant ?_⟩
  exact fun _ _ _ _ _ _ _ t _ m => (t.graph _ _ (m x) (m y)).symm

theorem digit_is_real (m : V.mem x V.omega) : V.mem x (C V) :=
  (V.laws.power_spec _ _).mpr (V.omega_ord.1 _ m)

theorem below_real (m : V.mem A (C V)) (k : V.mem x A) : V.mem x (C V) :=
  digit_is_real ((V.laws.power_spec _ _).mp m _ k)

end IU13B2.Dyadic.InternalTree.Loom
