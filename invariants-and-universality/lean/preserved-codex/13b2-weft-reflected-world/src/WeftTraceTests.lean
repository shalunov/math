import WeftOldTrace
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

def resultingTests (sys : System V P L T D₀ φ ψ) (A Q₀ R₀ X Y K π i : V.obj)
    (G : Set V.obj) (e : Inclusion V E) (z : E.obj) :=
  ∃ a R, V.mem a V.omegaOne ∧ V.mem V.empty a ∧ Count V a ∧ ∃ l : Cut V P a R,
    ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V G R),
      let N := Cross.graph (cut_order sys.iter.orderOn l)
      ∃ j : Inclusion (extension N h) E,
        (∀ i, j.j ((checkInclusion N h).j i) = e.j i) ∧
        ∃ p τ, p ∈ segment V G R ∧ j.j (h.name τ) = z ∧
          ∃ t q B, readsGraph N t Q₀ R₀ p q τ ∧ JointTests N A B t X Y K π i

theorem from_one [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (k : Cut V P V.omegaOne Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (b : Mounted s N₀ Y₀ U₀ S₀)
    {r v H Z : (extension M g).obj} (u : OnOld V Q₀ R₀ G (checkInclusion M g) r v H)
    (w : OldTrace (checkInclusion M g) A v Z) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ X Y K U F i π z, Circuit V X Y U F ∧ V.mem i X ∧ Grid V π ∧
      (∀ x, E.mem x (C E) → (E.mem x Z ↔ pairedTest E (e.j X) (e.j Y) (e.j K) (e.j π) (e.j i) x z)) ∧
      resultingTests sys A Q₀ R₀ X Y K π i G e z := by
  intro E e
  have oe := omega_one sys (.inl V.laws.omegaTwo_spec.2.1) k M g
  obtain ⟨X,Y,K,U,F,i,π,z,c,m,d,x₀,v₀⟩ := old_trace_point e oe w
  obtain ⟨D,f,y,h,j⟩ := compile_joint c m K π
  have t := (joint_iff c m d j e A v z).mp x₀
  have o (x) (l : V.mem x (C V)) : ∃ y, V.mem y (C V) ∧ e.j y = E.app v (e.j x) := by
    obtain ⟨_,a,r₀,_⟩ := w.2 _ l
    exact ⟨_,a,r₀⟩
  obtain ⟨a,R,j₀,n,l,p,g₀,j₁,t₀,p₀,τ,r₀,z₀,h₀⟩ :=
    trace_cut sys k M g s.right y h z ((graph_point e u o z).mp t)
  obtain ⟨t₁,q,B,o₁,u₁⟩ := two_tests sys p j₀ n s b _ h₀
  exact ⟨X,Y,K,U,F,i,π,z,c,m,d,v₀,a,R,j₀,n,l,p,g₀,j₁,t₀,p₀,τ,r₀,z₀,t₁,q,B,o₁,paired_tests c m d j u₁⟩

end IU13B2.Dyadic.InternalTree.Loom
