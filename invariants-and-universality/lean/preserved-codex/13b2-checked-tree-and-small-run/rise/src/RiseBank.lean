import RiseChainBound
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

theorem bank_under_CH (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V) (m : V.Map τ V.omegaTwo Y) :
    let B := Cross.graph sys.iter.orderOn
    ∃ b, V.Map b V.omegaTwo V.omegaTwo ∧
      ∀ C₀, Bank13B2.Club V C₀ → ∃ a Q, V.mem a C₀ ∧ V.Cofinality V.omegaOne a ∧
        closedUnder V b a ∧ ∃ c : Cut V P a Q,
        ∀ {G : Set V.obj} (g : Generic (internalOrder sys.iter.orderOn) G),
        ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q),
          let W := Cross.graph (cut_order sys.iter.orderOn c)
          let E := extension W h
          let e := checkInclusion W h
          ∃ Z, output E (e.j a) (e.j V.omegaOne) E.omega Z ∧
            ∀ x, V.mem x a → ∀ i, V.mem i V.omegaOne → ∀ n, V.mem n V.omega →
              (E.mem (e.j n) (E.app (E.app Z (e.j x)) (e.j i)) ↔
                (extension B g).mem (IU11121.Extension.check B g (V.ordered i n)) (g.name (V.app τ x))) :=
  Cross.bank_of_names sys.iter (chain_bound sys hc) m

end IU13B2.Dyadic.InternalTree.Rise
