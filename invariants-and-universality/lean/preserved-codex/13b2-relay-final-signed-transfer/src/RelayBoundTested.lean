import RelayBoundSigns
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

theorem certified_iff (d : Grid V π) (r : GraphReader V) :
    certifiedRead V V.omega V.empty V.one V.two r J F π z x y (registered V π z) β ↔
      instantRead V r J F π z x y β := by
  unfold certifiedRead instantRead
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl
      ((and_congr Iff.rfl (and_congr Iff.rfl (checked_sign_iff d))).trans and_assoc))

theorem moved_cert (e : Inclusion V E) (F : E.obj) (r : GraphReader V) (d : Grid V π)
    (z x y : V.obj) (β : Prop) :
    certAt E (push F (push E.omega (e.j ∘ probes V r π z x y))) (registered V π z) β ↔
      instantRead E (moveReader e r) (e.j V.omegaTwo) F (e.j π) (e.j z) (e.j x) (e.j y) β := by
  change certifiedRead E E.omega (e.j V.empty) (e.j V.one) (e.j V.two)
    (moveReader e r) (e.j V.omegaTwo) F (e.j π) (e.j z) (e.j x) (e.j y) (registered V π z) β ↔ _
  have p : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  have v : e.j V.two = E.two := (e.succ _).trans (congrArg E.succ p)
  rw [v,p,e.zero,registered_move e d]
  exact certified_iff (grid_up d e) _

noncomputable def certifiedProbe (mode β : Prop) :=
  both (probe_formula β).choose (cert_formula mode β).choose

theorem evaluated_cert (M : Presentation O) (g : Generic O G) (r : GraphReader V)
    (a : ∃ K b w, runs r (checkInclusion M g) K b w) (d : Grid V π) (z x y : V.obj) (β : Prop) :
    codedRun M g r π z x y β ↔ evaluated M g (certifiedProbe (registered V π z) β)
      (probes V r π z x y) := by
  let E := extension M g
  let e := checkInclusion M g
  have u := evaluated_probe M g r a π z x y β
  unfold evaluated certifiedProbe
  rw [holds_both E.toSets]
  constructor
  · intro i
    have f := (((graph_slots r π z x y).map e.j).prepend E.omega).prepend (filterObj M g)
    exact ⟨u.mp i,(cert_formula _ _).choose_spec.1 E _ f
      ((moved_cert e _ _ d _ _ _ _).mpr ((instant_iff M g r a π z x y β).mp i))⟩
  exact fun i => u.mpr i.1

end IU13B2.Dyadic.InternalTree.Loom
