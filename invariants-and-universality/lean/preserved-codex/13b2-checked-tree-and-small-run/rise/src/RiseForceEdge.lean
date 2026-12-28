import RiseKeep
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


theorem force_edge (sys : System V P L T D₀ φ₀ ψ₀) (a : V.mem x V.omegaTwo)
    (r₀ : V.mem r P) (pr : Bank13B2.Prefix V r x b)
    (dense : ∀ y, V.mem y P → early V y x → V.atPair L y b →
      ∃ z w, V.mem z P ∧ early V z x ∧ V.atPair L z y ∧ V.atPair r x w ∧
        (w = v ∨ Construction.Row V D₀ x z (V.ordered w v))) :
    ∃ w, V.atPair r x w ∧ extendsAt V D₀ r x w v := by
  obtain ⟨Q,E,N,J,s,h,_,_,sp⟩ := sys.cells _ a
  have l := restricted_site sys.base s a
  have m := prefix_condition sys.iter r₀ (ord_mem V.laws.omegaTwo_spec.1.1 a) pr
  have u := prefix_early pr
  obtain ⟨_,w,_,_,_,e,_⟩ := dense _ m u (sys.iter.orderOn.refl _ m)
  refine ⟨_,e,?_⟩
  by_cases k : w = v
  · exact .inl k
  refine .inr ⟨b,pr,front_test sp h ((l _).mpr ⟨m,u⟩) ?_⟩
  intro y t
  obtain ⟨i,j⟩ := h.2.1 _ _ t
  obtain ⟨p,c⟩ := (l _).mp i
  obtain ⟨z,w',d,f,g,e',eq⟩ := dense y p c
    ((sys.base.2.2 _ _ p m).mpr ((s.2.2 _ _ i j).mp t))
  obtain rfl := ((sys.iter.conditions _).mp r₀).1.2.1 _ _ _ e e'
  exact ⟨_,(s.2.2 _ _ ((l _).mpr ⟨d,f⟩) i).mpr ((sys.base.2.2 _ _ d p).mp g),eq.resolve_left k⟩

theorem compress (it : Iteration V P L T D₀) (a : V.mem x V.omegaTwo)
    (r₀ : V.mem r P) (pr : Bank13B2.Prefix V r x b)
    (d₀ : V.mem d P) (e : early V d x) (l : V.atPair L r d) : V.atPair L b d :=
  (it.projections.restrict _ a _ _ r₀ pr).2.2.1 _ d₀ e l

end IU13B2.Dyadic.InternalTree.Rise
