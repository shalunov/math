import GroupTopology1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators


variable {U P A₁ I δ Z e o : S.{u}} {α : Type (u+2)} [AddCommGroup α]
    {μ : AddGroupNorm α}

variable (p : Evaluation V N U P e A₁ I Z δ μ)

theorem metricGuest (c : Frame V m) (top : Top p o) :
    Images.MetricGuest V N (tuple U e A₁ I o Z δ) δ Z := by
  refine ⟨⟨sound p c top,?_⟩,⟨p.distance,p.values,⟨P,p.square,p.pairs,p.fn⟩,
    ?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro a b d h
    obtain ⟨x,y,z⟩ := sumTyped p h
    exact (sumIff p y x z).mpr ((p.addition _ _ _ h).trans (add_comm _ _))
  · exact fun a b d h => (p.compare _ _ _ h).cut (nonneg p a b)
  · intro x hx y hy
    constructor
    · intro h n k hn
      apply (readsBelow p hx hy n k).mpr
      rw [gap,(p.same _ hx _ hy).mp h,sub_self,map_zero]
      unfold dyad
      positivity
    intro z
    by_contra ne
    obtain ⟨n,k,hn,_,r⟩ := dyadBetween le_rfl (gapPos p hx hy ne)
    exact r.not_ge (((readsBelow p hx hy n k).mp (z n k hn)).le)
  · intro x y t h
    have u := (prodPair p.pairs).mp (typed p.fn h).1
    exact sameDistance p u.2 u.1 h (gapSwap p _ _)
  · intro x y z n k l j _ _ h g
    obtain ⟨hx,hy⟩ := distTyped p h
    have hz := (distTyped p g).2
    rw [readsBelow p hx hz,dyadAdd]
    exact (gapTriangle p _ y _).trans_lt (add_lt_add
      ((readsBelow p hx hy n k).mp h) ((readsBelow p hy hz l j).mp g))
  · intro x hx n k _
    obtain ⟨b,hb,h⟩ := ball p c top hx n k
    exact ⟨_,hb,fun y => (h y).trans (and_congr_right fun hy => (readsBelow p hx hy n k).symm)⟩
  · intro d hd x hx
    obtain ⟨_,subU,w⟩ := (top.2 _).mp hd
    obtain ⟨ε,pos,s⟩ := w _ hx
    obtain ⟨n,k,hn,_,b⟩ := dyadBetween le_rfl pos
    exact ⟨n,k,hn,fun y hy u => s _ hy (((readsBelow p (subU x hx) hy n k).mp u).trans b)⟩
  intro x y z h r u
  obtain ⟨hx,_,hz⟩ := sumTyped p h
  apply sameDistance p hx hz u
  change gap p x z = gap p e y
  rw [gap,gap,p.addition _ _ _ h,p.zero,zero_sub]
  congr 1
  abel

variable (L : Rules c W N)
variable {F : Type} [AddCommGroup F] [DecidableEq F] {k : ℕ} {p : Fin k → ℕ × ℕ}
  {u₀ : Site W →₀ F} {l : Finset (Site W)}
open IU179.Packing
variable [Fintype F] [One F] {Q : S.{u}} {x₀ y₀ z₀ : Site W →₀ F}

theorem primeMetric (q : Space V W N F U₀ E₀ P₀ A₀ D₀ I₀) (prices : Prices V N Q) :
    ∃ Z δ o, Distance L F U₀ P₀ Z δ ∧ Images.MetricGuest V N
      (tuple U₀ (N.tick 0) A₀ I₀ o Z δ) δ Z := by
  obtain ⟨Z,δ,d⟩ := distanceGraph L q prices
  obtain ⟨p,_⟩ := evaluateSpace L q d
  obtain ⟨o,t⟩ := topology p c
  exact ⟨Z,δ,o,d,metricGuest p c t⟩

end IU1795.Ordinary.Fourth
end
