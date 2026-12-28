import RiseRealEquality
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

theorem bounded_stage (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {f : (extension M g).obj}
    (l : (extension M g).Map f (extension M g).omegaOne (C (extension M g)))
    (club : Bank13B2.Club V C₀) :
    ∃ a Q, V.mem a C₀ ∧ V.Cofinality V.omegaOne a ∧ ∃ c : Cut V P a Q,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q),
        let W := Cross.graph (cut_order sys.iter.orderOn c)
        let E := extension W h
        let e := checkInclusion W h
        let v := checkInclusion M g
        ∃ j : Inclusion E (extension M g),
          (∀ x, j.j (e.j x) = v.j x) ∧
          (∀ t, (extension M g).mem t (j.j (filterObj W h)) ↔
            (extension M g).mem t (filterObj M g) ∧ (extension M g).mem t (v.j Q)) ∧
          (∀ x, j.j (h.name x) = interpret (extension M g) (j.j (filterObj W h)) (v.j x)) ∧
          CH E ∧ ∃ y, E.Map y E.omegaOne (C E) ∧ j.j y = f := by
  obtain ⟨a,Q,i,cf,c,h,y,t,u⟩ := sequence_stage sys hc M g l club
  let W := Cross.graph (cut_order sys.iter.orderOn c)
  obtain ⟨j,k,s,b⟩ := segment_inclusion M g W h
  have a₂ := club.sub _ i
  exact ⟨_,_,i,cf,c,h,j,k,s,b,cut_CH sys hc a₂ c W h,y,t,
    arrays_equal (checkInclusion W h) (checkInclusion M g) j k
      (omega_one sys (.inl a₂) c W h) (full_omega_one sys M g) t l u⟩

end IU13B2.Dyadic.InternalTree.Rise
