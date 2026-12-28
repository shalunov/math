import RiseBank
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

theorem thin_index (m : OrderOn V Q L) (c : Bank13B2.chain V Q L)
    (s : Meets V Q L G) (X U : V.obj) :
    ∃ A, V.AtMost A V.omegaOne ∧
      ∀ i x, V.mem i V.omegaOne → V.mem x X → Bank13B2.read V G U (V.ordered x i) →
        ∃ p ∈ G, V.mem p A ∧ ∃ y, V.mem y X ∧ HasValue V Q L U y i p := by
  obtain ⟨T,b⟩ := V.relate V.omegaOne Q (push X (V.env U))
    (fun e => ∃ x t, V.mem x (e 2) ∧ t = V.ordered x (e 0) ∧ V.atPair (e 3) t (e 1)) (by int16410)
  obtain ⟨f,n,r⟩ := thin_family m V.omegaOne T
  obtain ⟨A,_,a,j⟩ := thin_total c (V.refl_bound _) n r
  refine ⟨A,a,?_⟩
  rintro i x i₀ x₀ ⟨q,u,k⟩
  obtain ⟨p,h,l⟩ := (agrees m s (r i i₀)).mp
    ⟨_,u,(b.2 _ _ i₀ (s.inside _ u)).mpr ⟨x,_,x₀,rfl,k⟩⟩
  obtain ⟨p₀,z,v,w,d⟩ := (r _ i₀).1 _ l
  obtain ⟨y,t,y₀,eq,e⟩ := (b.2 _ _ i₀ v).mp w
  exact ⟨_,h,j _ i₀ _ l,y,y₀,t,eq,p₀,z,v,e,d⟩

theorem unique_one (c : V.AtMost A V.omegaOne)
    (l : ∀ x, V.mem x X → ∃ i p, V.mem i V.omegaOne ∧ V.mem p A ∧ HasValue V P L U x i p ∧
      ∀ y, V.mem y X → HasValue V P L U y i p → y = x) : V.AtMost X V.omegaOne := by
  obtain ⟨B,t⟩ := V.cartesian V.omegaOne A
  obtain ⟨_,r⟩ := V.relate X B (push P (push L (push U (V.env X)))) (fun e =>
    UniqueValue V (e 2) (e 3) (e 4) (e 5) (e 0) (e 1))
    (by unfold UniqueValue HasValue Bank13B2.positive; int16410)
  change V.Rel X B _ (UniqueValue V P L U X) at r
  refine trans (disjoint_codes r ?_ ?_) (product_one (refl_bound _ _) c t)
  · intro x a
    obtain ⟨i,p,b,d,e,f⟩ := l _ a
    exact ⟨_,(product_entry t _ _).mpr ⟨b,d⟩,_,_,rfl,e,f⟩
  rintro x y _ x₀ _ _ ⟨i,p,rfl,h,_⟩ ⟨_,_,e,_,w⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact w _ x₀ h

end IU13B2.Dyadic.InternalTree.Rise
