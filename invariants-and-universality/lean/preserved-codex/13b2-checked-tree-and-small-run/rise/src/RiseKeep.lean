import RiseCrossing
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


theorem local_replace (it : Iteration V P L T D₀) (o : V.Ordinal x)
    (p₀ : V.mem p P) (a₀ : Bank13B2.Prefix V p x a)
    (z₀ : V.mem z P) (j : early V z x) (l : V.atPair L z a) :
    ∃ r, V.mem r P ∧ V.atPair L r p ∧ Bank13B2.Prefix V r x z ∧
      ∀ v, V.atPair r x v ↔ V.atPair p x v := by
  obtain ⟨d,u⟩ := (it.conditions _).mp p₀
  obtain ⟨e,w⟩ := (it.conditions _).mp z₀
  obtain ⟨r,f,t,b⟩ := splice_graph d e j
  have lo : below V D₀ r p := by
    intro i v h
    by_cases m : V.mem i x
    · obtain ⟨v',h',k⟩ := (it.order _ _ z₀ (prefix_condition it p₀ o a₀)).mp l i v
        ((restrict_pair a₀ _ _).mpr ⟨h,m⟩)
      refine ⟨_,(b _ _).mpr (.inl h'),?_⟩
      rcases k with k|⟨y,s,n⟩
      · exact .inl k
      exact .inr ⟨y,(Bank13B2.shorten t (o.1 _ m)).mp s,n⟩
    exact ⟨v,(b _ _).mpr (.inr ⟨h,m⟩),.inl rfl⟩
  have r₀ : V.mem r P := by
    apply no_bad_coordinate it f
    intro i v a i' h
    rcases (b _ _).mp i' with g|g
    · obtain ⟨_,_,y,k,l⟩ := w _ _ g
      exact ⟨_,_,(Bank13B2.shorten t (o.1 _ (j _ ⟨v,g⟩))).mp y,k,l⟩
    obtain ⟨_,_,pr,rfl,h₀⟩ := u _ _ g.1
    obtain ⟨s,ps⟩ := prefix_exists V r i
    have m := ord_mem V.laws.omegaTwo_spec.1.1 a
    have y₀ := prefix_condition it p₀ m pr
    have s₀ := allowed_prefix ps m f h it
    exact ⟨s,_,ps,rfl,it.strengthen _ _ _ _ a y₀ s₀ (prefix_early pr) (prefix_early ps)
      ((it.order _ _ s₀ y₀).mpr (both_prefixes m ps pr lo)) h₀⟩
  refine ⟨_,r₀,(it.order _ _ r₀ p₀).mpr lo,t,?_⟩
  intro v
  rw [b]
  exact ⟨fun k => k.elim (fun y => (not_self (j _ ⟨_,y⟩)).elim) And.left,
    fun y => .inr ⟨y,not_self⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
