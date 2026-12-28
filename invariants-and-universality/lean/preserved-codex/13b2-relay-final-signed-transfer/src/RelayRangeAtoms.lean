import RelayRangeNext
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

theorem liftable.mem (i j : Nat) :
    liftable (fun V _ _ s => V.mem (s i) (s j)) :=
  localTest (fun V => Recordable.atom V (i+2) (j+2))
    (fun _ _ e _ _ _ _ _ => e.mem _ _)

theorem liftable.sub (i j : Nat) :
    liftable (fun V _ _ s => V.sub (s i) (s j)) := by
  apply localTest
  · intro V
    unfold parameters Sets.sub
    apply Recordable.every
    exact (Recordable.atom V 0 (i+3)).imp (Recordable.atom V 0 (j+3))
  intro K V e _ _ _ _ s
  simp only [Function.comp_apply,Sets.sub,oldAll1,e.mem]

theorem liftable.isNumber (i : Nat) : liftable (fun V _ _ s => V.mem (s i) V.omega) := by
  apply localTest
  · exact fun V => Recordable.nat V (i+2)
  intro K V e _ _ _ _ s
  simp only [Function.comp_apply,←e.natural,e.mem]

theorem liftable.bit (r i j : Nat) :
    liftable (fun V _ π s => Bit V π (s r) (s i) (s j)) :=
  localTest (fun V => Recordable.bit V 1 (r+2) (i+2) (j+2))
    (fun _ _ e _ _ _ _ _ => old_bit e _ _ _ _)

theorem liftable.linked (D T f i j : Nat) :
    liftable (fun V _ π s => linkedIndices V π (s D) (s T) (s f) (s i) (s j)) :=
  (liftable.mem i D).both ((liftable.mem j T).both (liftable.bit f i j))

theorem liftable.link (r D t T f : Nat) :
    liftable (fun V _ π s => columnLink V π (s r) (s D) (s t) (s T) (s f)) :=
  localTest (fun V => Recordable.link V 1 (r+2) (D+2) (t+2) (T+2) (f+2))
    (fun _ _ e _ _ _ _ _ => oldLink e _ _ _ _ _ _)

theorem liftable.down (r D : Nat) :
    liftable (fun V _ π s => downwardClosed V π (s r) (s D)) :=
  localTest (fun V => Recordable.downwardClosed V 1 (r+2) (D+2))
    (fun _ _ e _ _ _ _ _ => oldDownward e _ _ _)

theorem liftable.column (r D : Nat) (ι : Nat → Nat) (θ : Formula) :
    liftable (fun V _ π s => diagramSat V π (s r) (s D) (s ∘ ι) θ) :=
  localTest (fun V => record_column V θ 1 (r+2) (D+2) (fun i => ι i+2))
    (fun _ _ e _ _ _ _ s => diagram_absolute e _ _ _ θ (s ∘ ι))

theorem liftable.digits (r : Nat) (ι : Nat → Nat) (θ : Formula) :
    liftable (fun V _ π s => diagramSat V π (s r) V.omega (s ∘ ι) θ) := by
  apply localTest
  · exact fun V => record_digits V θ 1 (r+2) (fun i => ι i+2)
  intro K V e _ _ d _ s
  rw [←e.natural]
  exact diagram_absolute e d _ _ θ (s ∘ ι)

end IU13B2.Dyadic.InternalTree.Loom
