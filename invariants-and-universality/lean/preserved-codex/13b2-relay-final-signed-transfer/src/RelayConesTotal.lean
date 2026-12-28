import RelayConesJoint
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

open IU11121.Hull

noncomputable def jointLaws (l : List Formula) :=
  belowLaws (jointRequests.map coreCut) ++ l

def jointProbe (V : ZFCModel.{0}) (l : List Formula) (π z x y : V.obj) (β : Prop) :=
  ∃ U Y P L B, ∃ s : Fin 24 → V.obj, Count V U ∧ Count V Y ∧
    finiteProbe V (jointLaws l) z x y β U Y P L B (readWindow s) ∧ s 4 = π ∧
    ∃ H, StrongSection V U H π (jointRequests.map coreCut) ∧ jointMasters V H ∧
      V.mem P H ∧ V.mem L H ∧ (∀ j, V.mem (s j) H) ∧ LocalFilter V P L H (SetOf V B)

theorem jointProbe.eq (d : Grid V π) :
    sectionProbe V (jointLaws l) π z x y β ↔ jointProbe V l π z x y β := by
  constructor
  · rintro ⟨U,Y,P,L,B,s,n,f,rfl⟩
    have k := ZFCModel.trans (sub_bound f.pair.sub) n
    have g : finiteProbe V (belowLaws (jointRequests.map coreCut)) z x y β U Y P L B (readWindow s) :=
      { f with axioms := fun _ i => f.axioms _ (List.mem_append_left _ i) }
    obtain ⟨H,w,p,q,i,c⟩ := g.inner k d
    exact ⟨U,Y,P,L,B,s,k,n,f,rfl,H,w,w.joint,p,q,i,c⟩
  rintro ⟨U,Y,P,L,B,s,_,n,f,m,_⟩
  exact ⟨U,Y,P,L,B,s,n,f,m⟩

theorem jointLaws.at_reader {r : GraphReader V} (h : testsAt M r π z l) :
    testsAt M r π z (jointLaws l) := by
  intro x y u v θ i
  rcases List.mem_append.mp i with a|b
  · exact (belowLaws.true_in _).at_reader M r π z x y u v _ a
  exact h _ _ u v _ b

end IU13B2.Dyadic.InternalTree.Loom
