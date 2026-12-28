import RiseAmalgam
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

open Cross
variable (σ₀ : Cross.Stage V P L T D₀ Q R a)
variable (h₀ : Generic (internalOrder σ₀.it.orderOn) G)
variable (W₀ : Stock (σ₀.world h₀)) (t₀ : DyadicTables T D₀ a σ₀.site (σ₀.before h₀) W₀)

local notation "I" => segment V G Q

include σ₀ h₀
theorem dense_fiber (d : DenseOn V R L X) (per : permitted V T a I v) :
    ∃ r u, V.mem r X ∧ Fiber V a R I r u ∧ linked V D₀ a I u v := by
  obtain ⟨H,l⟩ := V.cut Q (push X (push a (push D₀ (V.env v))))
    (fun s => ∃ r u, V.mem r (s 1) ∧ Bank13B2.Prefix V r (s 2) (s 0) ∧ V.atPair r (s 2) u ∧
      (u = s 4 ∨ ∃ z w, z = V.ordered u (s 4) ∧ w = V.ordered (s 2) z ∧ V.atPair (s 3) (s 0) w))
    (by unfold Bank13B2.Prefix; int16410)
  obtain ⟨x,g,h|h⟩ := (σ₀.before h₀).ground H
  · obtain ⟨_,r,u,m,n,z,c⟩ := (l _).mp h
    refine ⟨_,_,m,⟨d.1 _ m,z,_,g,n⟩,c.imp id ?_⟩
    rintro ⟨_,_,rfl,rfl,j⟩
    exact ⟨_,g,j⟩
  obtain ⟨y,k,b,r⟩ := σ₀.insert_at h₀ g per
  obtain ⟨p,i,j,u,w⟩ := append_value σ₀.it σ₀.here ((σ₀.left _).mp k.2).1 ((σ₀.left _).mp k.2).2 r
  obtain ⟨t,m,f⟩ := d.2 p ((σ₀.right _).mpr ⟨i,j⟩)
  obtain ⟨z,e⟩ := prefix_exists V t a
  have o := ord_mem V.laws.omegaTwo_spec.1.1 σ₀.here
  have t₁ := ((σ₀.right _).mp (d.1 _ m)).1
  have z₁ := prefix_condition σ₀.it t₁ o e
  have z₂ := (σ₀.left _).mpr ⟨z₁,prefix_early e⟩
  have p₁ := (σ₀.it.order _ _ t₁ i).mp f
  have zy := (σ₀.it.order _ _ z₁ ((σ₀.left _).mp k.2).1).mpr (both_prefixes o e u p₁)
  obtain ⟨v',b',j'⟩ := p₁ _ _ w
  apply False.elim
  apply h z ⟨z₂,g.2,(cut_order σ₀.it.orderOn σ₀.left).transitive _ _ _ z₂ k.2 g.2 zy b⟩
  refine (l _).mpr ⟨z₂,_,_,m,e,b',j'.imp id ?_⟩
  rintro ⟨_,y',b₀⟩
  exact ⟨_,_,rfl,rfl,equal_prefix y' e ▸ b₀⟩

include t₀ in
theorem sheet_valid (k : Sheet V a R A X N) :
    ∀ x, (σ₀.world h₀).mem x ((σ₀.before h₀).name N) → Triple W₀ x := by
  intro x m
  obtain ⟨p,v,r,⟨i,_,_,j,b⟩,z,rfl⟩ := (points σ₀.site (σ₀.before h₀) k x).mp m
  exact t₀.names _ (permit σ₀ (p := p) ⟨i,j,r,z,b⟩)

include t₀ in
theorem sheet_dense (d : DenseOn V R L X) (k : Sheet V a R R X N) :
    DenseTriples W₀ ((σ₀.before h₀).name N) := by
  refine ⟨sheet_valid σ₀ h₀ W₀ t₀ k,?_⟩
  intro x m
  obtain ⟨v,p,rfl⟩ := t₀.full _ m
  obtain ⟨r,u,j,f,w⟩ := dense_fiber σ₀ h₀ d p
  obtain ⟨i,l,e⟩ := f.2.2
  have q := permit σ₀ f
  exact ⟨_,(points σ₀.site (σ₀.before h₀) k _).mpr
    ⟨_,_,_,⟨f.1,f.1,j,f.2.1,e⟩,l,rfl⟩,t₀.names _ q,m,(t₀.compares _ _ q p).mpr w⟩

end IU13B2.Dyadic.InternalTree.Rise
