import RiseFiber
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

theorem locate (f : Fiber V a R I p u) (l : linked V D₀ a I v u)
    (per : permitted V T a I v) (j : x ∈ I) :
    ∃ q y, Fiber V a R I q v ∧ V.atPair L q p ∧
      Bank13B2.Prefix V q a y ∧ y ∈ I ∧ V.atPair L y x := by
  obtain ⟨z,k,d⟩ := f.2.2
  obtain ⟨r,r₀,rz,rx⟩ := (σ₀.before_meets h₀).directed _ _ k j
  obtain ⟨t,t₁,tr,h⟩ := σ₀.insert_at h₀ r₀ per
  obtain ⟨y,b,yt,c⟩ := σ₀.extend_at h₀ l t₁
  obtain ⟨m,n⟩ := (σ₀.left _).mp b.2
  obtain ⟨q,ok,e,i,w⟩ := append_value σ₀.it σ₀.here m n
    (strengthen_t σ₀.it σ₀.here σ₀.left t₁.2 b.2 yt h)
  have a₁ := (σ₀.right _).mpr ⟨ok,e⟩
  have o := cut_order σ₀.it.orderOn σ₀.left
  have yr := o.transitive _ _ _ b.2 t₁.2 r₀.2 yt tr
  exact ⟨_,_,⟨a₁,w,y,b,i⟩,ordered_last σ₀ f a₁ i w d (o.transitive _ _ _ b.2 r₀.2 k.2 yr rz) c,
    i,b,o.transitive _ _ _ b.2 r₀.2 j.2 yr rx⟩

theorem common_last (f : Fiber V a R I p u) (k : Fiber V a R I q v)
    (per : permitted V T a I w) (b : linked V D₀ a I w u) (c : linked V D₀ a I w v) :
    Bank13B2.common V R L p q := by
  obtain ⟨x,i,d⟩ := f.2.2
  obtain ⟨_,y,m,l,e,j,r⟩ := locate σ₀ h₀ k c per i
  obtain ⟨z,t,zy,g⟩ := σ₀.extend_at h₀ b j
  obtain ⟨q',ok,n,o,u⟩ := append_value σ₀.it σ₀.here ((σ₀.left _).mp t.2).1
    ((σ₀.left _).mp t.2).2 (strengthen_t σ₀.it σ₀.here σ₀.left j.2 t.2 zy
      (by obtain ⟨_,_,k,rfl,d⟩ := ((σ₀.it.conditions _).mp ((σ₀.right _).mp m.1).1).2 _ _ m.2.1
          exact equal_prefix k e ▸ d))
  have hz := (σ₀.right _).mpr ⟨ok,n⟩
  have zx := (cut_order σ₀.it.orderOn σ₀.left).transitive _ _ _ t.2 j.2 i.2 zy r
  exact ⟨_,hz,ordered_last σ₀ f hz o u d zx g,
    (cut_order σ₀.it.orderOn σ₀.right).transitive _ _ _ hz m.1 k.1
      (ordered_last σ₀ m hz o u e zy (.inl rfl)) l⟩

include t₀ in
theorem back (f : Fiber V a R I p u) (k : Fiber V a R I q v)
    (d : Linked W₀ ((σ₀.before h₀).name u) ((σ₀.before h₀).name v)) :
    Bank13B2.common V R L p q := by
  obtain ⟨_,d₁,d₂⟩ := d
  obtain ⟨w,per,rfl⟩ := t₀.full _ d₁.1
  exact common_last σ₀ h₀ f k per
    ((t₀.compares _ _ per (permit σ₀ f)).mp d₁.2.2) ((t₀.compares _ _ per (permit σ₀ k)).mp d₂.2.2)

end IU13B2.Dyadic.InternalTree.Rise
