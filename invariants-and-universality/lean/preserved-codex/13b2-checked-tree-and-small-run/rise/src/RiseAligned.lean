import RiseRestriction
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

def Aligned (sys : System V P L T D₀ φ₀ ψ₀) {G : Set V.obj}
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (X Y Z : (extension M g).obj) (a : V.obj) :=
  ∀ Q (c : Cut V P a Q) (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q)),
    let u := checkInclusion (Cross.graph (cut_order sys.iter.orderOn c)) h
    let v := checkInclusion M g
    ∃ X' Y' Z', CellsAgree u v a V.omega X' X ∧ CellsAgree u v a V.omega Y' Y ∧
      CellsAgree u v a V.omegaOne Z' Z

theorem align (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (X Y Z : (extension M g).obj) (c₀ : Bank13B2.Club V C₀) :
    ∃ B, Bank13B2.Club V B ∧ V.sub B C₀ ∧ ∀ a, V.mem a B → Aligned sys M g X Y Z a := by
  obtain ⟨_,t⟩ := V.cartesian V.omegaOne V.omega
  obtain ⟨_,s⟩ := V.cartesian V.omegaOne V.omegaOne
  obtain ⟨b₁,f₁,r₁⟩ := common_bound sys hc M g (slot_bound t) X
  obtain ⟨b₂,f₂,r₂⟩ := common_bound sys hc M g (slot_bound t) Y
  obtain ⟨b₃,f₃,r₃⟩ := common_bound sys hc M g (product_one (refl_bound _ _) (refl_bound _ _) s) Z
  obtain ⟨_,k₁,e₁,z₁⟩ := joint_club c₀ f₁
  obtain ⟨_,k₂,e₂,z₂⟩ := joint_club k₁ f₂
  obtain ⟨_,k₃,e₃,z₃⟩ := joint_club k₂ f₃
  refine ⟨_,k₃,fun _ i => e₁ _ (e₂ _ (e₃ _ i)),?_⟩
  intro a i Q c h
  have y := k₃.sub _ i
  obtain ⟨X',x⟩ := r₁ _ _ y (z₁ _ (e₂ _ (e₃ _ i))) c h
  obtain ⟨Y',w⟩ := r₂ _ _ y (z₂ _ (e₃ _ i)) c h
  obtain ⟨Z',u⟩ := r₃ _ _ y (z₃ _ i) c h
  exact ⟨X',Y',Z',cell_agreement t x,cell_agreement t w,cell_agreement s u⟩

end IU13B2.Dyadic.InternalTree.Rise
