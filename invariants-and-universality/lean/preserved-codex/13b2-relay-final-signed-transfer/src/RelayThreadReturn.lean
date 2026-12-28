import RelayThreadBase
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

theorem Reindex.thread_return [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    {forms' : List Formula} {H' D' χ' k' : V.obj}
    (v : Reindex V P L k' χ' H' A₁ U₀ f₀ D' forms')
    (req : ∀ θ ∈ priorRequests, θ ∈ forms')
    (small : V.sub (V.app f V.omegaTwo) A₁) (top : V.mem (V.app f V.omegaTwo) A₁)
    (c : Cut V P (V.app f V.omegaTwo) Y) (m : V.mem p Y) (a : V.mem p A₁) :
    ∃ ρ q K σ, Clock V A₁ A ρ (V.app f V.omegaTwo) ∧
      V.app ρ (V.app f V.omegaTwo) = V.omegaTwo ∧
      (∀ a, V.mem a A → V.mem a V.omegaTwo → V.app ρ (V.app f a) = a) ∧
      V.mem q P ∧ boundedRows V A₁ P K ∧ namesRows V A₁ f₀ P K σ ∧
      records V P L A₁ U₀ f₀ ρ V.omega V.empty V.empty (V.app f V.omegaTwo) q K ∧
      ∀ G, ∀ g : Generic (internalOrder sys.iter.orderOn) G, q ∈ G →
        let X := projectedHit V K G
        LocalFilter V Y L A₁ X ∧ p ∈ X ∧
        Visible (checkInclusion (Cross.graph sys.iter.orderOn) g) (g.name σ) (ownFilter V A₁ f₀ X) := by
  obtain ⟨ρ,cl,e,l⟩ := w.inverse_clock small top
  have u := w.time_in w.height (.inr rfl)
  have o := V.laws.omegaTwo_spec.1.1
  have z : Cut V P (V.app ρ (V.app f V.omegaTwo)) P := by rw [e]; exact whole sys.iter
  obtain ⟨q,K,b,k,j,d⟩ := v.thread_base sys req cl (.inr e) (ord_mem o u) (o.1 _ u) (.inl u)
    top w.cut_limit (own_height w.pick.1.c w.height).2.1 c z m a
  obtain ⟨σ,r⟩ := name_rows v.pick.1.c P K
  refine ⟨ρ,q,K,σ,cl,e,l,b,k,r,j,?_⟩
  intro G g h X
  have t := d _ G g h
  have s : namesRows V A₁ f₀ (Cross.graph sys.iter.orderOn).carrier K σ := by
    rwa [graph_carrier]
  exact ⟨t.1,t.2,rows_visible s g (fun _ _ => Iff.rfl)⟩

end IU13B2.Dyadic.InternalTree.Loom
