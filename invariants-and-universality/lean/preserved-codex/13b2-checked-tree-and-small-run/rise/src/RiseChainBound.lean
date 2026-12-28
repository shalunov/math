import RiseNarrow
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

theorem chain_bound (sys : System V P L T D₀ φ₀ ψ₀) (h : CH V) : Bank13B2.chain V P L := by
  obtain ⟨θ,e⟩ := lamp_code
  obtain ⟨Γ,c⟩ := chart_all sys e
  obtain ⟨H,F,ω,s,r,d⟩ := validation sys θ Γ
  intro U u v
  obtain ⟨δ,i,w⟩ := narrow sys h c d u v ω s r
  obtain ⟨B,b,l⟩ := profile_bound h i θ P L Γ
  obtain ⟨_,m⟩ := V.relate U B (push δ (push P (push L (push Γ (push H (push F (push V.omega (V.env U))))))))
    (fun t => ∃ A f n, Stamp V θ (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9) (t 2) (t 1) (t 0) A f n)
    (by apply ZFCModel.D.some; apply ZFCModel.D.some; apply ZFCModel.D.some; apply dStamp)
  change V.Rel U B _ (fun p Z => ∃ A f n, Stamp V θ P L Γ H F V.omega U δ Z p A f n) at m
  apply ZFCModel.trans (disjoint_codes m _ _) b
  · intro p p₀
    obtain ⟨Z,A,f,n,k⟩ := stamp_for ω s r θ L Γ δ u p₀
    refine ⟨Z,?_,_,_,_,k⟩
    obtain ⟨_,a,_,_,g,_,j,_,_,z⟩ := k
    exact l _ _ _ _ a g j z
  rintro p q _ _ q₀ _ ⟨_,_,_,j⟩ ⟨_,_,_,k⟩
  exact stamp_unique sys c d u v i i (refl _) j k (fun _ _ => id) (w _ q₀)

theorem cut_chain (sys : System V P L T D₀ φ₀ ψ₀) (h : CH V)
    (o : V.Ordinal a) (j : Cut V P a Q) : Bank13B2.chain V Q L := by
  intro U k b
  exact chain_bound sys h U (fun _ v => ((j _).mp (k _ v)).1)
    (fun _ _ i l e => b _ _ i l (restrict_common sys.iter o j (k _ i) (k _ l) e))

end IU13B2.Dyadic.InternalTree.Rise
