import RiseIterationResults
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


def ActualRun (V : ZFCModel.{0}) :=
  ∃ G, ∃ z : Generic (first V) G,
    let W := Ext z
    ck z V.omegaOne = W.omegaOne ∧ ck z (C V) = C W ∧ CH W ∧ Countable W.obj ∧
    ∃ P L T D φ ψ, ∃ sys : System W P L T D φ ψ, GroundResults sys ∧
      ∃ X, ∃ d : DenseOn W P L X,
        let N := Cross.graph (restricted_order sys.iter.orderOn d)
        let M := Cross.graph sys.iter.orderOn
        W.AtMost N.carrier W.omegaTwo ∧
        ∃ I, ∃ h : Generic (internalOrder (restricted_order sys.iter.orderOn d)) I,
          ∃ g : Generic (internalOrder sys.iter.orderOn) (Up W P L I),
            segment W (Up W P L I) X = I ∧ SameExtension N h M g ∧
            Countable (extension M g).obj ∧ FinalResults sys M g

theorem actual_run (V : ZFCModel.{0}) [Countable V.obj] : ActualRun V := by
  obtain ⟨⟨p,m⟩,_,t⟩ := preparation V
  obtain ⟨G,z,_⟩ := generate (first V) m
  obtain ⟨o,l,hc⟩ := t z
  let W := Ext z
  have c : Countable W.obj := extension_countable (pres V) z
  obtain ⟨P,L,T,D,φ,ψ,sys⟩ := Construction.system W
  obtain ⟨X,d,k,_,w⟩ := small_presentation sys hc
  obtain ⟨a,i,_⟩ := d.2 _ (blank sys.iter)
  obtain ⟨I,h,_⟩ := generate (internalOrder (restricted_order sys.iter.orderOn d)) (p := a) i
  obtain ⟨g,y,v⟩ := w h
  exact ⟨G,z,o,l,hc,c,P,L,T,D,φ,ψ,sys,ground_results sys hc,X,d,k,I,h,g,y,v,
    extension_countable _ g,final_results sys hc _ g⟩

theorem run_result (h : ActualRun V) : ∃ E : ZFCModel.{0}, Countable E.obj ∧ AssertionI E ∧
    DyadicAgreement E := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,_,_,_,a,b,_⟩ := h
  exact ⟨_,c,a,b⟩

theorem consistency_agreement (h : ConZFC) :
    IU16410.Consistent (fun E => AssertionI E ∧ DyadicAgreement E) := by
  obtain ⟨V,c⟩ := IU11121.Hull.countable_model h
  obtain ⟨E,_,l⟩ := run_result (actual_run V)
  exact ⟨E,l⟩

end IU13B2.Dyadic.InternalTree.Rise
