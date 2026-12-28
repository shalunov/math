import RiseEdges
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

theorem glue (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (k : Cut V P (V.succ a) R) (e : Restricted V L Q E)
    (r : Law V Q E a T D₀) (c : Screen V Q E b U)
    (b₀ : V.mem b Q) (m : V.mem q R) (pr : Bank13B2.Prefix V q a b) (h : V.atPair q a w)
    (all : ∀ t, V.mem t U → ∃ y v, Reading.Master V R L A y ∧ Bank13B2.Prefix V y a t ∧
      V.atPair y a v ∧ Construction.Row V D₀ a t (V.ordered w v)) : Reading.Master V R L A q := by
  have o := ord_mem V.laws.omegaTwo_spec.1.1 ha
  have q₀ := ((k _).mp m).1
  refine ⟨m,?_⟩
  intro D d dd s i j
  obtain ⟨p,s₀⟩ := (k _).mp i
  obtain ⟨x,u⟩ := prefix_exists V s a
  have p' := prefix_condition it p o u
  have xq := (l _).mpr ⟨p',prefix_early u⟩
  have bx := (it.order _ _ p' ((l _).mp b₀).1).mpr (both_prefixes o u pr
    ((it.order _ _ p q₀).mp j))
  obtain ⟨t,n,z,zq,zx,zt⟩ := c.2.2 _ ((e _ _).mpr ⟨xq,b₀,bx⟩)
  obtain ⟨y,v,my,py,yv,tw⟩ := all t n
  obtain ⟨y₀,y₁⟩ := (k _).mp my.1
  obtain ⟨f,sf,_⟩ := (it.order _ _ p q₀).mp j _ _ h
  have xw := last_edge it q₀ p j u h sf
  have zx' := ((e _ _).mp zx).2.2
  have t₀ := ((e _ _).mp zt).2.1
  have zt' := ((e _ _).mp zt).2.2
  have z₀ := (l _).mp zq
  have zv := r.2.1 _ _ _ _ t₀ zq zt tw
  have cmp : Construction.Row V D₀ a z (V.ordered f v) := by
    rcases xw with rfl|xw
    · exact zv
    exact r.2.2 _ _ _ _ zq (r.2.1 _ _ _ _ xq zq zx xw) zv
  obtain ⟨b',b₁,b₂,b₃,b₄⟩ := append_value it ha z₀.1 z₀.2 (r.1 _ _ _ xq zq zx (last_row it p u sf))
  have j' := (k _).mpr ⟨b₁,b₂⟩
  have l' := append_le it ha p s₀ b₁ u b₃ zx' sf b₄ (.inl rfl)
  have l₀ := append_le it ha y₀ y₁ b₁ py b₃ zt' yv b₄ (.inr cmp)
  obtain ⟨d',m₀,m₁,u₀,h₁,h₂,h₃⟩ := my.2 D d dd b' j' l₀
  exact ⟨d',m₀,m₁,u₀,h₁,(cut_order it.orderOn k).transitive _ _ _ h₁ j' i h₂ l',h₃⟩

end IU13B2.Dyadic.InternalTree.Rise
