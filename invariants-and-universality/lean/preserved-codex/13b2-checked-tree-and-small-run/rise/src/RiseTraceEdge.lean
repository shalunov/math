import RiseBatch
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

theorem front_test (sp : Spec V Q E a N D' T D₀) (h : Presented V Q E)
    (i : V.mem b Q)
    (dense : ∀ y, V.atPair E y b → ∃ t, V.atPair E t y ∧ Construction.Row V D₀ a t (V.ordered v w)) :
    Construction.Row V D₀ a b (V.ordered v w) := by
  obtain ⟨t,_,r⟩ := dense _ (h.1 _ i)
  obtain ⟨_,k,l,_⟩ := (spec_test sp).mp r
  refine (spec_test sp).mpr ⟨i,k,l,?_⟩
  obtain ⟨O,M,rfl,rfl⟩ := SyntaxAll.realize h
  apply (interpret_iff M _ _ ((M.valid _).mp i)).mpr
  intro x xb f
  obtain ⟨y,n,z⟩ := dense x ((M.edge _ _).mpr xb)
  have a₀ := (M.edge _ _).mp n
  have u := (interpret_iff M _ _ a₀.1).mp ((spec_test sp).mp z).2.2.2
  obtain ⟨_,_,no⟩ := u y (self a₀.1) (IU11121.Forcing.monotone _ _ _ f a₀)
  exact False.elim no

theorem track_edge (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (k : Cut V P (V.succ a) R) (e : Restricted V L Q E)
    (r : Presented V Q E) (law : Law V Q E a T D₀) (sp : Spec V Q E a N D' T D₀)
    (b₀ : V.mem b Q) (m : Front V P Q L A a b F) (c : Screen V Q E b U)
    (all : ∀ s, V.mem s U → ∃ v, NextOffer V L R A a (V.succ a) F s v ∧
      Construction.Row V D₀ a s (V.ordered w v))
    (d₀ : V.atPair F t d) (x₀ : V.mem x Q) (xt : V.atPair L x t) (du : V.atPair d a u) :
    Construction.Row V D₀ a x (V.ordered w u) := by
  obtain ⟨t₀,tb,d₁,_⟩ := m.1 _ _ d₀
  have tr := r.2.2
  have tx := (e _ _).mpr ⟨x₀,t₀,xt⟩
  apply front_test sp r x₀
  intro y yx
  have yt := tr _ _ _ yx tx
  obtain ⟨s,a₀,z,z₀,zy,zs⟩ := c.2.2 _ (tr _ _ _ yt ((e _ _).mpr ⟨t₀,b₀,tb⟩))
  obtain ⟨v,⟨t',d',p,f,h,j,q,l,pr,vir,g⟩,cmp⟩ := all s a₀
  have s₀ := (r.2.1 _ _ zs).2
  have zt' := tr _ _ _ zs ((e _ _).mpr ⟨s₀,(m.1 _ _ f).1,h⟩)
  obtain rfl := m.2.1 _ _ _ _ d₀ f ⟨_,z₀,((e _ _).mp (tr _ _ _ zy yt)).2.2,((e _ _).mp zt').2.2⟩
  have hp := prefix_condition it d₁ (ord_mem V.laws.omegaTwo_spec.1.1 (next_coord ha)) j
  have pu := (restrict_pair j _ _).mpr ⟨du,(V.mem_succ _ _).mpr (.inr rfl)⟩
  refine ⟨z,zy,law.2.1 _ _ _ _ s₀ z₀ zs ?_⟩
  rcases last_edge it hp ((k _).mp g.1).1 l pr pu vir with e₀|e₀
  · exact e₀ ▸ cmp
  exact law.2.2 _ _ _ _ s₀ cmp e₀

end IU13B2.Dyadic.InternalTree.Rise
