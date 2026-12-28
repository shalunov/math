import IU1772StationsTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem growth (l : Governed i U f (Station N n t U R X T j))
    (xy : pair x y ∈ f) (uv : pair u v ∈ f) (k : x ∈ u) : y ⊆ v := by
  have ui := (pair_mem_prod.mp (l.1.1 uv)).1
  obtain ⟨xi,yu⟩ := pair_mem_prod.mp (l.1.1 xy)
  have p := (l.2 _ ui _ uv).2.2.2.1.1
  have s := (l.2 _ xi _ xy).1
  exact fun _ h => p _ (s h) ⟨x,k,y,yu,part_pair.mpr ⟨xy,k,yu⟩,h⟩

theorem past_closed (o : OrdinalSet i)
    (l : Governed i U f (Station N n t U R X T j)) : Invariant U R (past U i f) := by
  intro r rr x h y k z zu e
  obtain ⟨_,m,p,a,au,g,xa⟩ := mem_sep.mp h
  obtain ⟨_,s,q,b,bu,w,yb⟩ := mem_sep.mp k
  have step (v) (vi : v ∈ i) (u) (uu : u ∈ U) (d : pair v u ∈ f) (xu : x ∈ u) (yu : y ∈ u) :
      z ∈ past U i f :=
    mem_sep.mpr ⟨zu,v,vi,u,uu,d,(l.2 _ vi _ d).2.2.1.2 _ rr _ xu _ yu _ zu e⟩
  rcases o.2.2 m p s q with d|d|d
  · exact step _ q _ bu w (growth l g w d xa) yb
  · subst s
    have eq := (l.1.2 m p).unique g w
    exact step _ q _ bu w (eq ▸ xa) yb
  exact step _ p _ au g xa (growth l w g d yb)

theorem limit_rule (o : OrdinalSet i)
    (l : Governed i U f (Station N n t U R X T j)) (b : Below N (past U i f) n)
    (zt : z ∈ t) (face : Face t (past U i f) z) (lim : LimitIndex i) :
    Station N n t U R X T j i f (past U i f) := by
  refine ⟨fun _ k => (mem_sep.mp k).1,b,⟨?_,past_closed o l⟩,
    ⟨fun _ u k => mem_sep.mpr ⟨u,k⟩,.inl ⟨lim,fun _ k => (mem_sep.mp k).2⟩⟩,
    z,zt,face,.inl lim⟩
  intro x k
  obtain ⟨r,ri⟩ := lim.1
  obtain ⟨u,p,_⟩ := l.1.2 _ ri
  have d := l.2 _ ri _ p
  have m := d.2.2.1.1 k
  exact mem_sep.mpr ⟨d.1 m,r,ri,u,(pair_mem_prod.mp (l.1.1 p)).2,p,m⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
end
