import WeftCorrectedTests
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

def correctedTests (sys : System V P L T D₀ φ ψ) (A Q₀ R₀ X Y K π i : V.obj)
    (G : Set V.obj) (e : Inclusion V E) (z : E.obj) :=
  ∃ a R, V.mem a V.omegaOne ∧ V.mem V.empty a ∧ Count V a ∧ ∃ l : Cut V P a R,
    ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V G R),
      let N := Cross.graph (cut_order sys.iter.orderOn l)
      ∃ j : Inclusion (extension N h) E,
        (∀ i, j.j ((checkInclusion N h).j i) = e.j i) ∧
        ∃ p τ, p ∈ segment V G R ∧ j.j (h.name τ) = z ∧
          ∃ t q B, readsGraph N t Q₀ R₀ p q τ ∧ JointTests N A B t X Y K π i ∧ completeTests N t X Y K π i A


theorem all_tests [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (k : Cut V P V.omegaOne Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G) (A : V.obj) (v₀ : vertical V A) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ Q₀ R₀, ∃ s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty, (∃ N Y U S, Mounted s N Y U S) ∧
    ∃ r v H, OnOld V Q₀ R₀ G e r v H ∧
      (∀ x, V.mem x (C V) → ∃ y, V.mem y (C V) ∧ e.j y = E.app v (e.j x)) ∧
    ∀ Z, BorelC E Z →
      (∀ x, V.mem x (C V) → (E.mem (e.j x) Z ↔ E.atPair (e.j A) (e.j x) (E.app v (e.j x)))) →
    ∃ X Y K U F i π z, Circuit V X Y U F ∧ V.mem i X ∧ Grid V π ∧
      (∀ x, E.mem x (C E) → (E.mem x Z ↔ pairedTest E (e.j X) (e.j Y) (e.j K) (e.j π) (e.j i) x z)) ∧
      correctedTests sys A Q₀ R₀ X Y K π i G e z := by
  intro E e
  obtain ⟨Q₀,R₀,s,m,r,v,H,o,l,u⟩ := borel_tests sys k M g A
  refine ⟨Q₀,R₀,s,m,r,v,H,o,l,?_⟩
  intro Z z w
  obtain ⟨X,Y,K,U,F,i,π,z₀,c,b,d,t,a,R,n,h,j,p,g₀,e₀,j₀,p₀,τ,v₁,v₂,t₀,q,B,x,y⟩ := u Z z w
  exact ⟨X,Y,K,U,F,i,π,z₀,c,b,d,t,a,R,n,h,j,p,g₀,e₀,j₀,p₀,τ,v₁,v₂,t₀,q,B,x,y,
    repair_tests d v₀ y⟩

end IU13B2.Dyadic.InternalTree.Loom
