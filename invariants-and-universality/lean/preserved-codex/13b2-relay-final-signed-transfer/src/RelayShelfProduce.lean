import RelayShelfDigits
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

theorem readyFor.labels (a : readyFor V U l) (t : V.isTrans U) (ω : V.mem V.omega U) :
    ∀ θ ∈ labelLaws, Sat V U (V.env V.omega) θ := by
  have b := t _ ω _ V.laws.infinity.1.1
  exact (a V.empty V.empty b b ⟨⟨fun _ i => (V.laws.empty_spec _ i).elim,
    fun _ _ _ i => (V.laws.empty_spec _ i).elim⟩,fun _ i => (V.laws.empty_spec _ i).elim⟩).labels

theorem readyFor.digits (a : readyFor V U l) (h : Diagram V π Y d r)
    (b : downwardClosed V π r D) (s : inColumn V d Y U D)
    (t : V.isTrans U) (n : V.mem i D) (w : V.app d i = V.omega) :
    shelfDigits V π r D i l := by
  have ω := ((s.2 _).mp n).2
  rw [w] at ω
  refine ⟨fun θ j => (h.zero_labels s n w θ).mpr (a.labels t ω _ j),?_⟩
  intro P L q p m _ k θ j
  have o := a _ _ ((s.2 _).mp p).2 ((s.2 _).mp m).2 ((h.exact_graph s t p m).mp k)
  apply everyReading.digits h b s
  intro X B _ y _
  have d₀ : readWindow (V.app d ∘ fun _ => i) = V.env V.omega :=
    funext fun v => (window_constant (V.app d i) v).trans w
  rw [w,d₀]
  exact o.universal _ _ y _ j

theorem shelfDigits.masters [Countable V.obj]
    (h : Diagram V π Y d r) (s : inColumn V d Y U D)
    (t : V.isTrans U) (k : Count V U) (g : Grid V π) (n : V.mem i D) (w : V.app d i = V.omega)
    (m : shelfDigits V π r D i shelfLaws)
    (z : V.mem π U) (p : V.mem P U) (j : V.mem L U) (o : exactGraph V P L)
    (M : Presentation O) (g₀ : Generic O G) :
    let e := checkInclusion M g₀
    let E := extension M g₀
    ∀ F, LocalFilter E (e.j P) (e.j L) (e.j U) (SetOf E F) →
      ∃ X, forcingPair E (e.j U) X (e.j P) (e.j L) F ∧ Count E X ∧
        FirstTrace.Fragment E X ∧ ∀ W : Stock E, ∃ X₀ P' Q T R,
          localJoint E X W X₀ P' Q T R ∧ masterJoint E X W T R :=
  (m.ready h s t k g n w P L p j o).joint M g₀ g z

end IU13B2.Dyadic.InternalTree.Loom
