import RiseBothSmall
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


def ProperSystem (V : ZFCModel.{0}) (P L : V.obj) :=
    ∃ y, ∀ k χ H, Universe V k χ H → V.mem y H →
      ∃ f, Rule V H f ∧
        (∀ S, V.sub S H → Count V S → ∃ A, V.sub S A ∧ V.sub A H ∧ Count V A ∧
          V.mem V.omega A ∧ Closed V H f A) ∧
        ∀ A, V.sub A H → Count V A → V.mem V.omega A → Closed V H f A →
          ProperAt V P L A ∧ ∀ i, V.mem i V.omegaTwo → V.mem i A → Works V P L A i

def GroundResults (sys : System V P L T D₀ φ₀ ψ₀) :=
  ProperSystem V P L ∧ Bank13B2.chain V P L ∧
  (∀ A, Ready V P L A → ∀ p, V.mem p P → V.mem p A →
    ∃ q, V.atPair L q p ∧ Reading.Master V P L A q) ∧
  (∀ a Q, V.mem a V.omegaTwo → ∀ k : Cut V P a Q,
    ∀ M : Presentation (internalOrder (cut_order sys.iter.orderOn k)),
      ∀ {G} (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G),
        CH (extension M g)) ∧
  ∀ a Q, V.mem a V.omegaTwo → ∀ k : Cut V P a Q,
    ∀ M : Presentation (internalOrder (cut_order sys.iter.orderOn k)),
      Count V a → ∀ τ (l : List Formula) (params : List V.obj),
    ∃ k χ H A U f b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U f a b π τ d r v X Y Z l ∧ (∀ x ∈ params, V.mem x A) ∧
      Ready V P L A ∧ V.mem a A ∧
      ∀ p, V.mem p Q → V.mem p A → ∃ q, Serves M A b π τ d r v X Y p q ∧
        ∃ n, V.mem n V.omega ∧ V.app b n = p ∧ (∃ K f, ReaderData V π d r X Y v n K f) ∧
          ReadsTrace M A b π τ d r v X Y n p q

theorem ground_results (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V) : GroundResults sys :=
  ⟨proper_through_two sys,chain_bound sys hc,fun _ h _ => master sys h,
    fun _ _ i k M _ => cut_CH sys hc i k M,
    fun _ _ i k M m => trace_reader sys i k M m⟩

def FinalResults (sys : System V P L T D₀ φ₀ ψ₀)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :=
  let E := extension M g
  let j := checkInclusion M g
  j.j V.omegaOne = E.omegaOne ∧ j.j V.omegaTwo = E.omegaTwo ∧
  G = allShorter V G V.omegaTwo P ∧ AssertionI E ∧ DyadicAgreement E ∧
  ∀ A F, E.Map F (C E) (C E) → ContinuousTests E A → ∀ C₀, Bank13B2.Club V C₀ →
    ∃ B, Bank13B2.Club V B ∧ V.sub B C₀ ∧
      ∀ a, V.mem a B → V.Cofinality V.omegaOne a → TracedAt sys M g A F a

theorem final_results (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G) : FinalResults sys M g :=
  ⟨full_omega_one sys M g,full_omega_two sys hc M g,full_prior sys g,
    assertion_I (piece_agreement sys hc M g),dyadic_agreement sys hc M g,
    fun _ _ h t _ => trace_club sys hc M g _ _ h t⟩

end IU13B2.Dyadic.InternalTree.Rise
