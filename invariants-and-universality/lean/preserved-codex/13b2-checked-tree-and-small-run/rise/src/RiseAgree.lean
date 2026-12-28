import RiseTogether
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

def Matched (V : ZFCModel.{0}) (θ : Formula) (P Q L Γ a x y p : V.obj) :=
  ∀ i u, V.mem i V.omega → V.mem u Q → V.atPair L u p →
    ∃ z, V.mem z Q ∧ V.atPair L z u ∧
      ((Yes V θ Γ a x i z ∧ Yes V θ Γ a y i z) ∨
       (No V θ P L Γ a x i z ∧ No V θ P L Γ a y i z))

theorem matched_test (c : Charts V θ₀ P L T D₀ Γ) (a₀ : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (m : V.Map Γ V.omegaTwo B)
    (t : Quad V (V.app Γ a) Q E U F) (e : Restricted V L Q E)
    (h : Matched V θ₀ P Q L Γ a x y p) : TestsLike V θ₀ Q E U F V.omega p x y := by
  intro i u j l b
  obtain ⟨u₀,_,up⟩ := (e _ _).mp l
  obtain ⟨z,z₀,zu,d⟩ := h i u j u₀ up
  refine ⟨_,(e _ _).mpr ⟨z₀,u₀,zu⟩,(yes_iff m a₀ t).mp ?_⟩
  rcases d with a|a
  · exact a.2
  obtain ⟨s,v⟩ := (k _).mp u₀
  obtain ⟨w,r⟩ := (k _).mp z₀
  have u' := yes_mono c a₀ s v w r zu ((yes_iff m a₀ t).mpr b)
  obtain ⟨_,_,g⟩ := c
  obtain ⟨_,_,_,_,t',_,e',r',_⟩ := g _ a₀
  obtain ⟨rfl,rfl,rfl,rfl⟩ := quad_eq t t'
  exact (a.1 _ w r ((e' _ _).mp (r'.1 _ z₀)).2.2 u').elim

theorem decide_edge (c : Charts V θ₀ P L T D₀ Γ) (a₀ : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (h : Matched V θ₀ P Q L Γ a x y p)
    (u : Construction.Row V T a p x) (v : Construction.Row V T a p y) :
    Construction.Row V D₀ a p (V.ordered x y) := by
  have d := c
  obtain ⟨_,m,g⟩ := d
  obtain ⟨_,_,_,_,t,l,e,_,z⟩ := g _ a₀
  obtain rfl := cut_unique k l
  refine z _ _ _ u v (matched_test c a₀ l m t e h)
    (matched_test c a₀ l m t e ?_) _ rfl
  intro i u j n f
  obtain ⟨_,w,r,b⟩ := h _ _ j n f
  exact ⟨_,w,r,b.imp And.symm And.symm⟩

end IU13B2.Dyadic.InternalTree.Rise
