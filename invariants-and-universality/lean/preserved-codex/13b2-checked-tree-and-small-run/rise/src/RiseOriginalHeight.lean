import RiseActualRun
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


theorem actual_small_run [Countable V.obj] (o : V.Ordinal δ) (i : V.mem V.omega δ)
    (strong : ∀ a, V.mem a δ → ∃ b, V.mem b δ ∧ V.AtMost (V.power a) b) :
    (∃ b, V.mem b δ ∧ V.AtMost (pres V).carrier b) ∧
    ∃ G, ∃ z : Generic (first V) G,
      let W := Ext z
      ck z V.omegaOne = W.omegaOne ∧ ck z (C V) = C W ∧ CH W ∧ W.mem W.omegaTwo (ck z δ) ∧
      ∃ P L T D φ ψ, ∃ sys : System W P L T D φ ψ, GroundResults sys ∧
        ∃ X, ∃ d : DenseOn W P L X,
          let N := Cross.graph (restricted_order sys.iter.orderOn d)
          let M := Cross.graph sys.iter.orderOn
          W.AtMost N.carrier W.omegaTwo ∧ (∃ b, W.mem b (ck z δ) ∧ W.AtMost N.carrier b) ∧
          ∃ I, ∃ h : Generic (internalOrder (restricted_order sys.iter.orderOn d)) I,
            ∃ g : Generic (internalOrder sys.iter.orderOn) (Up W P L I),
              let E := extension M g
              let e := checkInclusion M g
              segment W (Up W P L I) X = I ∧ SameExtension N h M g ∧
              E.mem E.omegaTwo (e.j (ck z δ)) ∧ Countable E.obj ∧ FinalResults sys M g := by
  obtain ⟨G,z,k,l,m,_,P,L,T,D,φ,ψ,sys,u,X,d,t,I,h,g,r,y,c,w⟩ := actual_run V
  have a := prep_height z o i strong
  refine ⟨preparation_small i strong,G,z,k,l,m,a,P,L,T,D,φ,ψ,sys,u,X,d,t,⟨_,a,t⟩,I,h,g,
    r,y,?_,c,w⟩
  rw [←w.2.1]
  exact ((checkInclusion (Cross.graph sys.iter.orderOn) g).mem _ _).mpr a

end IU13B2.Dyadic.InternalTree.Rise
