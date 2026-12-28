import RelayPatternOrigin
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

def pinnedReading (V : ZFCModel.{0}) (l forms : List Formula) (S P L : V.obj)
    (r₀ : Nat → V.obj) (π z x y : V.obj) (β : Prop) :=
  ∃ U Y Q R B q, ∃ s : Fin 24 → V.obj,
    Count V U ∧ Count V Y ∧ finiteProbe V (decidingLaws l) z x y β U Y Q R B (readWindow s) ∧
    s 4 = π ∧ V.mem q B ∧ V.sub S U ∧
    agreesOn V forms S U P L Q R r₀ (readWindow s) ∧
    acceptedAll V (probe_formula β).choose U Q R q V.omega s ∧
    ∃ H, StrongSection V U H π (jointRequests.map coreCut) ∧ jointMasters V H ∧
      V.mem Q H ∧ V.mem R H ∧ (∀ j, V.mem (s j) H) ∧ LocalFilter V Q R H (SetOf V B)

theorem fixedPanel.pin (p : fixedPanel V l forms S P L r₀ π z x y β)
    (g : Grid V π) : pinnedReading V l forms S P L r₀ π z x y β := by
  obtain ⟨U,Y,Q,R,B,q,s,n,h,j,k,o,t,u⟩ := p
  have w := ZFCModel.trans (sub_bound h.pair.sub) n
  have b : finiteProbe V (belowLaws (jointRequests.map coreCut)) z x y β U Y Q R B (readWindow s) :=
    { h with axioms := fun _ i => h.axioms _ (List.mem_append_right _ (List.mem_append_left _ i)) }
  obtain ⟨H,a,m,c,i,d⟩ := b.inner w (j.symm ▸ g)
  refine ⟨U,Y,Q,R,B,q,s,w,n,h,j,k,t,u,?_,H,j ▸ a,a.joint,m,c,i,d⟩
  exact o.accepted h.pair w k h.omega (fun n => a.outer.transitive _ a.inner.inside _ (i n))
    (r₀ := requestSlots V Q R (readWindow s))
    (fun _ e => h.axioms _ (List.mem_append_left _ e)) h.pair.carrier

end IU13B2.Dyadic.InternalTree.Loom
