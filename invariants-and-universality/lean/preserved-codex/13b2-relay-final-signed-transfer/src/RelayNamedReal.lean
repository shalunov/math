import RelayLocalReal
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

def realOn (M : Presentation O) (τ p : V.obj) :=
  ∀ I, ∀ g : Generic O I, p ∈ I → (extension M g).mem (g.name τ) (C (extension M g))

theorem Reindex.named_real [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (c : Cut V P (V.app f V.omegaTwo) Y) (m : V.mem p P) (a : V.mem p A)
    (M : Presentation (internalOrder sys.iter.orderOn)) (y : V.mem M.edges A)
    (t : V.mem τ A) (h : realOn M τ p) :
    let N := Cross.graph (cut_order sys.iter.orderOn c)
    ∃ q K σ, V.mem q Y ∧ boundedRows V A Y K ∧ namesRows V A f Y K σ ∧
      ∀ I, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn c)) I, q ∈ I →
        let J := projectedHit V K I
        let e := checkInclusion N g
        LocalFilter V P L A J ∧ p ∈ J ∧
        LocalFilter V (V.app f P) (V.app f L) U (ownFilter V A f J) ∧
        Visible e (g.name σ) (ownFilter V A f J) ∧
        (extension N g).mem (localValue e (g.name σ) f τ) (C (extension N g)) ∧
        ∀ x z, V.mem x A → V.mem z A → ∃ d ∈ J, ∀ G,
          ∀ g' : Generic (internalOrder sys.iter.orderOn) G, d ∈ G →
          ((extension M g').mem (g'.name x) (g'.name z) ↔
            (extension N g).mem (localValue e (g.name σ) f x) (localValue e (g.name σ) f z)) := by
  intro N
  obtain ⟨q,K,q₀,k₀,z⟩ := w.whole_lift sys req c m a
  obtain ⟨σ,s⟩ := name_rows w.pick.1.c Y K
  refine ⟨q,K,σ,q₀,k₀,s,?_⟩
  intro I g i J e
  obtain ⟨l,j⟩ := z I g i
  have n : namesRows V A f N.carrier K σ := by
    dsimp [N]
    rwa [graph_carrier]
  have v : Visible e (g.name σ) (ownFilter V A f J) :=
    rows_visible n g (fun _ _ => Iff.rfl)
  obtain ⟨x₀,u⟩ := w.full_slice sys.iter M y l
  exact ⟨l,j,w.own_rows w.height (whole sys.iter) l,v,
    u.real v w.prod w.pick.2.1 x₀ t j h,fun _ _ a b => u.decides_mem v w.prod a b⟩

end IU13B2.Dyadic.InternalTree.Loom
