import RiseCofinal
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

theorem continuous_reals (sys : System V P L T D₀ φ₀ ψ₀)
    (j : V.mem J V.omegaTwo) (cf : V.Cofinality V.omegaOne J) (k : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (x : (extension M g).obj) (x₀ : (extension M g).mem x (C (extension M g))) :
    ∃ a R, V.mem a J ∧ ∃ l : Cut V P a R,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V G R),
        let N := Cross.graph (cut_order sys.iter.orderOn l)
        let E := extension N h
        ∃ y, E.mem y (C E) ∧ ∀ w : Inclusion E (extension M g),
          (∀ n, w.j ((checkInclusion N h).j n) = (checkInclusion M g).j n) → w.j y = x := by
  obtain ⟨τ,rfl⟩ := as_name g x
  obtain ⟨a,R,i,l,A,b,π,d,r,v,w,u,t⟩ := cf_reader sys j cf k M τ g
  have o := ord_mem V.laws.omegaTwo_spec.1.1 j
  have h := earlier_generic sys.iter o k l (o.1 _ i) (V.laws.omegaTwo_spec.1.1.1 _ j _ i) g
  let N := Cross.graph (cut_order sys.iter.orderOn l)
  let e := checkInclusion N h
  let E := extension N h
  obtain ⟨s,_,c⟩ := real_stream (M := N) h w.domain
  obtain ⟨y,y₀,z⟩ := scan_real E (e.j π) (e.j v) s
  refine ⟨_,_,i,l,h,y,y₀,?_⟩
  intro q a'
  apply digit_equality e (checkInclusion M g) q a' y₀ x₀
  intro n m
  have mn : E.mem (e.j n) E.omega := e.natural ▸ (e.mem _ _).mpr m
  exact (z _ mn).trans ((c.scan _).trans (by
    rw [←t]
    exact (w.digit g ((w.test G).mpr u) n m).symm))

end IU13B2.Dyadic.InternalTree.Rise
