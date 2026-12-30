import RelayLineUnit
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

def highTail (V : ZFCModel.{0}) (o x : V.obj) :=
  ∃ i, V.mem i o ∧ ¬V.mem i x ∧ ∀ j, V.mem j o → V.mem i j → V.mem j x

theorem highTail.iff (V : ZFCModel.{0}) (x : V.obj) :
    highTail V V.omega x ↔ ∃ y, V.mem y (C V) ∧ bitNext V V.omega x y := by
  constructor
  · rintro ⟨i,m,t,p⟩
    obtain ⟨y,h⟩ := V.cut V.omega (push i (V.env x))
      (fun s => s 0 = s 1 ∨ (V.mem (s 0) (s 1) ∧ V.mem (s 0) (s 2))) (by int16410)
    change ∀ j, V.mem j y ↔ V.mem j V.omega ∧ (j = i ∨ V.mem j i ∧ V.mem j x) at h
    refine ⟨y,(V.laws.power_spec _ _).mpr (fun _ u => ((h _).mp u).1),i,m,?_,t,
      (h _).mpr ⟨m,.inl rfl⟩,?_⟩
    · intro j a
      refine ⟨fun b => (h _).mpr ⟨V.omega_ord.1 _ m _ a,.inr ⟨a,b⟩⟩,?_⟩
      intro b
      rcases ((h _).mp b).2 with rfl|c
      · exact (not_self a).elim
      exact c.2
    intro j n l
    refine ⟨p _ n l,?_⟩
    intro a
    rcases ((h _).mp a).2 with rfl|c
    · exact not_self l
    exact not_self (InternalTree.left m c.1 _ l)
  rintro ⟨_,_,i,m,_,t,_,p⟩
  exact ⟨_,m,t,fun _ n l => (p _ n l).1⟩

theorem highTail.event (V : ZFCModel.{0}) : Event V (highTail V V.omega) := by
  have h : scene V (fun _ s => highTail V V.omega (s 0)) := by
    unfold highTail
    apply scene.someDigit
    apply scene.both (scene.mem V 0 1).neg
    apply scene.allDigits
    exact (scene.mem V 1 0).imp (scene.mem V 0 2)
  obtain ⟨π,d⟩ := grid_exists V
  obtain ⟨f,p,t⟩ := atReal_identity V
  apply (h.shows _ d (V.env f) (fun _ => p)).agree
  intro x m
  change highTail V V.omega (V.app f x) ↔ _
  rw [t _ m]

theorem binaryInterval.canonical (h : binaryInterval V X b) : BorelC V X := by
  obtain ⟨Y,c,d⟩ := (highTail.event V).neg
  have eq : X = Y := by
    apply V.laws.ext
    intro x
    rw [h.carrier]
    by_cases m : V.mem x (C V)
    · exact (and_iff_right m).trans ((not_congr (highTail.iff V x)).symm.trans (d _ m).symm)
    exact iff_of_false (fun w => m w.1) (fun t => m (c.1 _ t))
  exact eq.symm ▸ c

end IU13B2.Dyadic.InternalTree.Loom
