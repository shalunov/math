import RelayLiftTrace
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

theorem one_witness [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀)
    (w : constraints V D) (b : V.Map k (C V) D)
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {t : (extension (Cross.graph sys.iter.orderOn) g).obj}
    (ht : GraphTrace V Q₀ R₀ B k G (checkInclusion (Cross.graph sys.iter.orderOn) g) t) :
    ∃ J Q, V.mem J V.omegaOne ∧ V.mem V.empty J ∧ Count V J ∧ ∃ cut : Cut V P J Q,
      let M := Cross.graph (cut_order sys.iter.orderOn cut)
      ∃ q α, TraceCondition M Q₀ R₀ B k α q ∧
        ∃ I, ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn cut)) I,
          q ∈ I ∧ GraphTrace V Q₀ R₀ B k I (checkInclusion M h) (h.name α) := by
  obtain ⟨τ,rfl⟩ := as_name g t
  obtain ⟨p,_,trace⟩ := trace_condition (Cross.graph sys.iter.orderOn) g b ht
  obtain ⟨J,Q,j,n,c,cut,q,α,y⟩ := lift_trace sys s m w b trace
  obtain ⟨I,h,i⟩ := generate (internalOrder (cut_order sys.iter.orderOn cut)) y.1
  exact ⟨J,Q,j,n,c,cut,q,α,y,I,h,i,y.2 h i⟩

end IU13B2.Dyadic.InternalTree.Loom
