import RiseAligned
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

def ReflectsAt (sys : System V P L T D₀ φ₀ ψ₀)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (A F : (extension M g).obj) (a : V.obj) :=
  ∃ Q, ∃ c : Cut V P a Q,
    ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q),
      let N := Cross.graph (cut_order sys.iter.orderOn c)
      let K := extension N h
      let E := extension M g
      let u := checkInclusion N h
      let v := checkInclusion M g
      ∃ j : Inclusion K E,
        (∀ z, j.j (u.j z) = v.j z) ∧
        (∀ t, E.mem t (j.j (filterObj N h)) ↔ E.mem t (filterObj M g) ∧ E.mem t (v.j Q)) ∧
        (∀ x, j.j (h.name x) = interpret E (j.j (filterObj N h)) (v.j x)) ∧
        CH K ∧ j.j K.omegaOne = E.omegaOne ∧ j.j K.omegaTwo = E.omegaTwo ∧ Restricts j A F

theorem reflect_club (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (A F : (extension M g).obj) (f : (extension M g).Map F (C (extension M g)) (C (extension M g)))
    (c₀ : Bank13B2.Club V C₀) :
    ∃ B, Bank13B2.Club V B ∧ V.sub B C₀ ∧
      ∀ a, V.mem a B → V.Cofinality V.omegaOne a → ReflectsAt sys M g A F a := by
  obtain ⟨R,r⟩ := cuts_at V P
  obtain ⟨Y,t⟩ := V.cartesian V.omega P
  obtain ⟨_,z⟩ := final_lists sys hc M g r t
  obtain ⟨D,U,m,d⟩ := regular_list z
  obtain ⟨X,Y',Z,s⟩ := three_tables m d f A
  obtain ⟨B,b,u,l⟩ := align sys hc M g X Y' Z c₀
  refine ⟨_,b,u,?_⟩
  intro a i cf
  obtain ⟨Q,c⟩ := cut_exists V P a
  have a₀ := b.sub _ i
  have h := segment_generic sys.iter a₀ c g
  let N := Cross.graph (cut_order sys.iter.orderOn c)
  obtain ⟨j,k,p,q⟩ := segment_inclusion M g N h
  obtain ⟨_,_,_,x,y,v⟩ := l _ i _ c h
  have e := joint_list sys hc M g r t a₀ cf c N h j k d
  have o₁ := omega_one sys (.inl a₀) c N h
  have o₂ := omega_two sys hc (.inl a₀) c N h
  obtain ⟨e₁,e₂⟩ := packing k x y v (full_omega_one sys M g) (full_omega_two sys hc M g) a₀ e d s f
  exact ⟨Q,c,h,j,k,p,q,cut_CH sys hc a₀ c N h,
    (congrArg j.j o₁.symm).trans ((k _).trans (full_omega_one sys M g)),
    (congrArg j.j o₂.symm).trans ((k _).trans (full_omega_two sys hc M g)),restriction e₂ e₁ o₁⟩

end IU13B2.Dyadic.InternalTree.Rise
