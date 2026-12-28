import RiseAgreements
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

def MatchedAt (sys : System V P L T D₀ φ₀ ψ₀)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (x y : (extension M g).obj) (a : V.obj) :=
  let E := extension M g
  ∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a, ∃ X Y U S, Mounted s X Y U S ∧
    ∃ j : Inclusion (s.world g) E,
      (∀ z, j.j ((checkInclusion s.site (s.before g)).j z) = (checkInclusion M g).j z) ∧
      (∀ z, j.j ((s.before g).name z) =
        interpret E (j.j (filterObj s.site (s.before g))) ((checkInclusion M g).j z)) ∧
      ∃ A : Stock (s.world g), ∃ z : Generic (tripleOrder A) (s.active g A),
        FactorTower j A z ∧
        ∀ i : Inclusion (Ext (factor_first z)) E, (∀ t, i.j (ck (factor_first z) t) = j.j t) →
          E.Map (i.j (Dyadic.F (factor_first z))) (j.j (C (s.world g))) (j.j (C (s.world g))) ∧
          UnboundedMatch E x y (i.j (Dyadic.F (factor_first z)))

theorem successor_match (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {x y : (extension M g).obj}
    (f : (extension M g).Map x (extension M g).omegaOne (C (extension M g)))
    (v : (extension M g).InjOn x (extension M g).omegaOne)
    (l : (extension M g).Map y (extension M g).omegaOne (C (extension M g)))
    (c₀ : Bank13B2.Club V C₀) :
    ∃ a, V.mem a C₀ ∧ V.Cofinality V.omegaOne a ∧ MatchedAt sys M g x y a := by
  obtain ⟨a,_,_,i,cf,s,_,_,_,_,m,j,b,h,o,_,_,p,rfl,q,rfl⟩ := same_stage sys hc M g f l c₀
  obtain ⟨A⟩ := stock_exists (s.world g)
  obtain ⟨z,w⟩ := active_tower s m M g j h A
  exact ⟨a,i,cf,_,_,s,_,_,_,_,m,j,b,h,A,z,w,fun e k => agree_in_final (factor_first z) j e k o p v q⟩

end IU13B2.Dyadic.InternalTree.Rise
