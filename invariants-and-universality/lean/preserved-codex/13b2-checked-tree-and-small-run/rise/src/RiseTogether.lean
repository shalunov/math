import RiseMirror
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

theorem together (it : Iteration V P L T D₀) (c : Charts V θ₀ P L T D₀ Γ)
    (l : Lifts V P L A) (d : BitGuard V θ₀ P L Γ A)
    (m : Reading.Master V P L A r) (a₀ : V.mem a V.omegaTwo) (k : Cut V P a Q)
    (h : Mirrors V θ₀ P L Γ A B f g β) (a₁ : V.mem a β) (a₂ : V.mem a B)
    (e : FixedThrough V P L D₀ f g r a)
    (j : Doubles V f g p q) (p₀ : V.mem p P) (p₁ : V.mem p A) (q₀ : V.mem q P)
    (px : V.atPair p a x) (qy : V.atPair q a y)
    (r₀ : Bank13B2.Prefix V r a b) (u₀ : V.mem u Q) (ub : V.atPair L u b)
    (i₀ : V.mem i V.omega) :
    ∃ z, V.mem z Q ∧ V.atPair L z u ∧
      ((Yes V θ₀ Γ a x i z ∧ Yes V θ₀ Γ a y i z) ∨
       (No V θ₀ P L Γ a x i z ∧ No V θ₀ P L Γ a y i z)) := by
  obtain ⟨aa,w⟩ := h.2 _ a₁ a₂
  obtain ⟨D,v,k'⟩ := d _ _ _ _ aa p₁ p₀ px i₀
  obtain ⟨t,s,t₀,j₀,s₀,sr,su,st⟩ := master_decision it m l a₀ k v (guards_dense it k k') r₀ u₀ ub
  obtain ⟨t₁,et,bit⟩ := (k' _).mp j₀
  obtain ⟨t',h',t'₀⟩ := h.1 _ t₀ t₁
  have et' := (w _ _ h' t₁ t'₀).1 et
  have st' := fixed_cut it e h' t₁ t'₀ s₀ sr st et'
  obtain ⟨z,f₀⟩ := prefix_exists V s a
  have z₀ := prefix_condition it s₀ (ord_mem V.laws.omegaTwo_spec.1.1 a₀) f₀
  have ez := prefix_early f₀
  have zt := compress it a₀ s₀ f₀ t₁ et st
  have zt' := compress it a₀ s₀ f₀ t'₀ et' st'
  obtain ⟨y₀,n₀⟩ := (w _ _ j p₀ q₀).2.2 x y px qy t t' i h' i₀
  obtain ⟨u₁,eu⟩ := (k _).mp u₀
  refine ⟨z,(k _).mpr ⟨z₀,ez⟩,compress it a₀ s₀ f₀ u₁ eu su,?_⟩
  rcases bit with yes|no
  · exact .inl ⟨yes_mono c a₀ t₁ et z₀ ez zt yes,yes_mono c a₀ t'₀ et' z₀ ez zt' (y₀ yes)⟩
  exact .inr ⟨fun _ i j t => no _ i j (it.transitive _ _ _ i z₀ t₁ t zt),
    fun _ i j t => n₀ no _ i j (it.transitive _ _ _ i z₀ t'₀ t zt')⟩

end IU13B2.Dyadic.InternalTree.Rise
