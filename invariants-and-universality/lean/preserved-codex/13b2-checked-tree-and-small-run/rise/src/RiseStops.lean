import RiseStamp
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

theorem stopping (h : CH V) (θ : Formula) (P L Γ H F U : V.obj) (u : V.mem β V.omegaTwo) :
    ∃ b, V.mem b V.omegaTwo ∧ Stops V θ P L Γ H F V.omega U V.omegaTwo β b := by
  obtain ⟨B,m,r⟩ := profile_bound h u θ P L Γ
  obtain ⟨D,l⟩ := V.cut V.omegaTwo (push β (push P (push L (push Γ (push H (push F (push V.omega (push U (V.env V.omegaTwo)))))))))
    (fun s => ∃ Z, Earliest V θ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 1) Z (s 0))
    (by apply ZFCModel.D.some; apply dEarliest)
  change ∀ x, V.mem x D ↔ V.mem x V.omegaTwo ∧
    ∃ Z, Earliest V θ P L Γ H F V.omega U V.omegaTwo β Z x at l
  obtain ⟨_,t⟩ := V.relate D B (push β (push P (push L (push Γ (push H (push F (push V.omega (push U (V.env V.omegaTwo)))))))))
    (fun s => Earliest V θ (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 2) (s 1) (s 0))
    (by apply dEarliest)
  change V.Rel D B _ (fun x Z => Earliest V θ P L Γ H F V.omega U V.omegaTwo β Z x) at t
  have small : V.AtMost D B := by
    apply disjoint_codes t
    · intro x i
      obtain ⟨_,Z,k⟩ := (l _).mp i
      obtain ⟨_,_,_,_,⟨_,a,_,_,b,_,c,_,_,z⟩,_⟩ := k.1
      exact ⟨_,r _ _ _ _ a b c z,k⟩
    exact fun _ _ _ i j _ => earliest_unique ((l _).mp i).1 ((l _).mp j).1
  obtain ⟨b,w,a⟩ := strict_bound (fun _ k => ((l _).mp k).1) (trans small m)
  exact ⟨_,w,fun _ _ i s => a _ ((l _).mpr ⟨i,_,s⟩)⟩

theorem closure_ordinal (h : CH V) (θ : Formula) (P L Γ H F U : V.obj) :
    ∃ δ, V.mem δ V.omegaTwo ∧ V.Cofinality V.omegaOne δ ∧
      ∀ β, V.mem β δ → Stops V θ P L Γ H F V.omega U V.omegaTwo β δ := by
  obtain ⟨_,k⟩ := V.relate V.omegaTwo V.omegaTwo (push P (push L (push Γ (push H (push F (push V.omega (push U (V.env V.omegaTwo))))))))
    (fun s => Stops V θ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
    (by unfold Stops
        repeat first | apply dEarliest | apply ZFCModel.D.every | apply ZFCModel.D.atom | apply ZFCModel.D.imp)
  obtain ⟨b,m,l⟩ := select k (fun _ u => stopping h θ P L Γ H F U u)
  have c : Club V V.omegaTwo :=
    ⟨refl _,fun _ u => ⟨_,next_coord u,end_mem _ _⟩,fun _ i _ => i⟩
  obtain ⟨X,x,y,z⟩ := joint_club c m
  obtain ⟨δ,v,s⟩ := club_one x
  refine ⟨δ,y _ v,s,?_⟩
  intro β i Z a a₀ e
  have d := y _ v
  have u := V.laws.omegaTwo_spec.1.1.1 _ d _ i
  exact (ord_mem V.laws.omegaTwo_spec.1.1 d).1 _ (z _ v _ _ i (m.2 _ u).2)
    _ (l _ u Z a a₀ e)

end IU13B2.Dyadic.InternalTree.Rise
