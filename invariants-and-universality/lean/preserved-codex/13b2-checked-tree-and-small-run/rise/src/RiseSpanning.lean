import RiseClimb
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


theorem to_target (sys : System V P L T D₀ φ₀ ψ₀) (e : Ready V P L A)
    (j₀ : V.mem J V.omegaTwo) (j₁ : V.mem J A) (r : Span V P L A J)
    (i₀ : V.mem i A) (l : V.sub i J) (i₁ : V.mem i V.omegaTwo) : Reaches V P L A i J := by
  have w := V.laws.omegaTwo_spec.1.1
  have o := ord_mem w j₀
  have s := w.1 _ j₀
  rcases w.2.2 _ _ i₁ j₀ with rfl|ij|ji
  · exact same_level sys.iter o
  · rcases split_ord o s with d|⟨k,u,rfl⟩
    · exact climb sys e o s (.inl j₀) r d ij i₀
    obtain ⟨_,_,_,_,prev,h,all,_⟩ := e
    have k₀ := s _ u
    have k₁ := prev _ k₀ j₁
    have ik : V.sub i k := ((V.mem_succ _ _).mp ij).elim
      (w.2.1 _ k₀ _) (fun g => g ▸ refl _)
    exact compose sys.iter i₁ k₀ ik (o.1 _ u) (r i k ij i₀ u k₁ ik)
      (unit_interval sys k₀ h j₁ (all k k₁ k₀))
  exact (not_self (l _ ji)).elim

def Failed (V : ZFCModel.{0}) (P L A Ω j : V.obj) :=
  V.mem j A ∧ ∃ i, V.mem i Ω ∧ V.mem i A ∧ V.sub i j ∧ ¬ Reaches V P L A i j

theorem spanning (sys : System V P L T D₀ φ₀ ψ₀) (e : Ready V P L A) :
    Span V P L A V.omegaTwo := by
  obtain ⟨_,d⟩ := (show Uniform (fun M s => Failed M (s 1) (s 2) (s 3) (s 4) (s 0)) by
    unfold Failed
    repeat first | apply reachesF | apply memF | apply subF | apply notF | apply con | apply exF)
  obtain ⟨B,p⟩ := V.cut V.omegaTwo (push P (push L (push A (V.env V.omegaTwo))))
    (fun s => Failed V (s 1) (s 2) (s 3) (s 4) (s 0)) ⟨_,d V⟩
  change ∀ j, V.mem j B ↔ V.mem j V.omegaTwo ∧ Failed V P L A V.omegaTwo j at p
  intro i j i₀ i₁ j₀ j₁ h
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,min⟩ := V.laws.foundation _ (nonempty_set ((p _).mpr ⟨j₀,j₁,i,i₀,i₁,h,no⟩))
  obtain ⟨x₀,x₁,z,v,z₁,l,n⟩ := (p _).mp y
  apply n
  have s := V.laws.omegaTwo_spec.1.1.1 _ x₀
  exact to_target sys e x₀ x₁ (fun _ _ z' a b c d => Classical.byContradiction
    fun u => min _ b ((p _).mpr ⟨s _ b,c,_,s _ z',a,d,u⟩)) z₁ l v

end IU13B2.Dyadic.InternalTree.Rise
