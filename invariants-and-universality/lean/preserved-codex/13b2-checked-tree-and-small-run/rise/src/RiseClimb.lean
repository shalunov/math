import RiseOccupy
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


def ClosedPrev (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ x, V.mem x V.omegaTwo → V.mem (V.succ x) A → V.mem x A

def Ready (V : ZFCModel.{0}) (P L A : V.obj) :=
  V.mem V.empty A ∧ V.mem P A ∧ ClosedDomains V P A ∧ ClosedNext V A ∧ ClosedPrev V A ∧
    Reading.ClosedPrefixes V A ∧ AllCuts V P L A ∧ Lifts V P L A ∧ Retrieval V P L A ∧
    ∃ w, V.Map w V.omega A ∧ V.Onto w V.omega A

theorem climb (sys : System V P L T D₀ φ₀ ψ₀) (h₀ : Ready V P L A)
    (o : V.Ordinal J) (s : V.sub J V.omegaTwo) (j : V.mem J V.omegaTwo ∨ J = V.omegaTwo)
    (z : Span V P L A J) (d : NoLast V J)
    (i₀ : V.mem i J) (i₁ : V.mem i A) : Reaches V P L A i J := by
  intro Q R l k b F m u
  obtain ⟨_,p₀,dom,c,_,_,_,r,ca,w,w₀,w₁⟩ := h₀
  obtain ⟨B,f,g,h,t,s',a₀,a₁,a₂⟩ := guarded sys.iter o s z ca p₀ w₀
    (show Tile V P L A J i b F from ⟨i₀,i₁,Q,l,m,u⟩)
  obtain ⟨q,hq,bq,agr⟩ := join_route sys.iter o k t
  refine ⟨q,occupy sys o s j c d w₁ dom t s' k r hq bq (fun _ a => (agr _ a).1),?_,?_⟩
  · rw [←a₀,←a₁]
    exact (agr _ V.laws.infinity.1.1).1
  rw [←a₂]
  exact preserve sys o s c d w₁ dom t s' k bq V.laws.infinity.1.1

theorem split_ord (o : V.Ordinal J) (s : V.sub J V.omegaTwo) : NoLast V J ∨ ∃ x, V.mem x J ∧ J = V.succ x := by
  by_cases d : NoLast V J
  · exact .inl d
  right
  apply Classical.byContradiction
  intro e
  apply d
  intro y m
  have i : V.sub (V.succ y) J := fun _ u =>
    ((V.mem_succ _ _).mp u).elim (o.1 _ m _) (fun g => g ▸ m)
  rcases ord_compare (ord_mem V.laws.omegaTwo_spec.1.1 (next_coord (s _ m))) o with l|l
  · exact (e ⟨_,m,V.laws.ext _ _ fun _ => ⟨l _,i _⟩⟩).elim
  exact l

end IU13B2.Dyadic.InternalTree.Rise
