import RiseRepeatArray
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

theorem same_stage (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {x y : (extension M g).obj}
    (f : (extension M g).Map x (extension M g).omegaOne (C (extension M g)))
    (l : (extension M g).Map y (extension M g).omegaOne (C (extension M g)))
    (c₀ : Bank13B2.Club V C₀) :
    ∃ a Q R, V.mem a C₀ ∧ V.Cofinality V.omegaOne a ∧
      ∃ s : Cross.Stage V P L T D₀ Q R a, ∃ X Y U S, Mounted s X Y U S ∧
        ∃ j : Inclusion (s.world g) (extension M g),
          (∀ z, j.j ((checkInclusion s.site (s.before g)).j z) = (checkInclusion M g).j z) ∧
          (∀ z, j.j ((s.before g).name z) =
            interpret (extension M g) (j.j (filterObj s.site (s.before g))) ((checkInclusion M g).j z)) ∧
          j.j (s.world g).omegaOne = (extension M g).omegaOne ∧
          ∃ p q, (s.world g).Map p (s.world g).omegaOne (C (s.world g)) ∧ j.j p = x ∧
            (s.world g).Map q (s.world g).omegaOne (C (s.world g)) ∧ j.j q = y := by
  obtain ⟨X,h⟩ := repeat_array _ f
  obtain ⟨Y,w⟩ := repeat_array _ l
  obtain ⟨B,c,d,r⟩ := align sys hc M g X Y X c₀
  obtain ⟨a,i,cf⟩ := club_one c
  obtain ⟨Q,k⟩ := cut_exists V P a
  obtain ⟨R,t⟩ := cut_exists V P (V.succ a)
  have a₀ := c.sub _ i
  obtain ⟨s,_,_,_,_,m⟩ := mount sys a₀ k t
  obtain ⟨j,u,_,v⟩ := segment_inclusion M g s.site (s.before g)
  obtain ⟨_,_,_,z,z',_⟩ := r _ i _ k (s.before g)
  obtain ⟨_,p,_⟩ := cf.2.1
  have b := (p.2 _ V.laws.omegaOne_spec.2.1).1
  have e := omega_one sys (.inl a₀) k s.site (s.before g)
  have o := full_omega_one sys M g
  have o' := full_omega_two sys hc M g
  obtain ⟨x',x₀,x₁⟩ := recover_array u z b a₀ h f e o o'
  obtain ⟨y',y₀,y₁⟩ := recover_array u z' b a₀ w l e o o'
  exact ⟨_,_,_,d _ i,cf,s,_,_,_,_,m,j,u,v,(congrArg j.j e.symm).trans ((u _).trans o),
    x',y',x₀,x₁,y₀,y₁⟩

end IU13B2.Dyadic.InternalTree.Rise
