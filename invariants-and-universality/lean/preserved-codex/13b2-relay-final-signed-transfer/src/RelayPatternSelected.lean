import RelayPatternConditional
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

def panelSource (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (Q₀ R₀ A f τ p : V.obj) :=
  ∃ r q π z a b a' b' S, hardware V J r ∧ exposedTape sys c M r ∧
    TraceCondition M Q₀ R₀ A f τ p ∧ readsGraph M r Q₀ R₀ p q τ ∧
    calibrated M r A π z a b a' b' ∧ alphabet V J S ∧
    (∀ x ∈ stored V r, V.mem x S) ∧
    ∀ checks, ∃ a, signedPanel V checks π S M.carrier M.edges (refArgs V r π z) a

theorem panel_source [Countable V.obj] {r : GraphReader V} (sys : System V P L T D₀ φ ψ)
    (c : Cut V P J Q) (j : V.mem J V.omegaOne) (n₀ : V.mem V.empty J)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : TraceCondition M Q₀ R₀ A f τ p) (a : readsGraph M r Q₀ R₀ p q τ)
    (v : vertical V A) (k : numericReader M r A) : panelSource sys c M Q₀ R₀ A f τ q := by
  have b : TraceCondition M Q₀ R₀ A f τ q :=
    ⟨a.1.1,fun {_} g t => h.2 g (g.weaker _ t _ a.1)⟩
  obtain ⟨r',q',d,e,t,S,o,w⟩ := physical_reader sys c j n₀ s M b
  obtain ⟨B,u,i⟩ := root_change s m c j n₀ t.1.1
  obtain ⟨π,z,a',b',c',d',v'⟩ := k.upgrade a t v u i
  refine ⟨r',q',π,z,a',b',c',d',S,d,e,b,t,v',o,w,?_⟩
  intro l
  unfold refArgs probes
  rw [←window_arguments]
  exact build_panel v'.1 l o _ _

end IU13B2.Dyadic.InternalTree.Loom
