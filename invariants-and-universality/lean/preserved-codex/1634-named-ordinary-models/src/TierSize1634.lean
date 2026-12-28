import LockedDescent1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {T V K D R X Y H : ZFSet.{u}}

include B in
theorem Ground.singleton_bound (v : Square M K) {i} (u : i ∈ M) :
    Below M {i} K := by
  have m := singleton_in B.space u
  have f : (({i} : ZFSet.{u}) : Set ZFSet.{u}).Finite := by
    rw [coe_singleton]
    exact Set.finite_singleton _
  exact B.compose m v.mem (B.finite_bound m f) (v.omega_le B)

include B in
theorem tier_size (v : StepBound M K H) (tx : Ranked M T) (vy : Ranked M V)
    (dm : D ∈ M) (rm : R ∈ M) (u : Tier M T V H D R) :
    Below M D K ∧ R ⊆ prod T V ∧ Below M R K := by
  obtain ⟨s,k,l,w⟩ := u
  have a := v.reduce B dm k
  have p := Ranked.mul B tx vy
  have sub : R ⊆ prod T V := by
    intro z e
    obtain ⟨i,m,x,b,rfl⟩ := mem_prod.mp (l e)
    exact pair_mem_prod.mpr ⟨s m,b⟩
  let L := relation D (prod T V) (fun i z => z ∈ R ∧ ∃ x ∈ M, z = pair i x)
  have lm : L ∈ M := B.rel dm p.1 (by internal_def)
  refine ⟨a,sub,v.base.union B p.1 dm lm
    (Ranked.mul B p (v.base.rank v.base.mem (B.idBound v.base.mem))) a ?_ rm sub ?_⟩
  · intro i j
    obtain ⟨A,m,d,t,f⟩ := w i j
    have im := B.transitive dm j
    have b := singleton_in B.space im
    refine ⟨prod {i} A,B.space.prod b m,?_,v.base.mul B b m
      (B.singleton_bound v.base im) (v.reduce B m t),?_⟩
    · intro z e
      obtain ⟨i',u,x,y,rfl⟩ := mem_prod.mp e
      exact pair_mem_prod.mpr ⟨(mem_singleton.mp u).symm ▸ s j,d y⟩
    intro z _ e
    obtain ⟨_,_,r,x,_,rfl⟩ := rel_mem.mp e
    exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,(f x (pair_mem_prod.mp (l r)).2).mpr r⟩
  intro z e
  obtain ⟨i,j,x,k,rfl⟩ := mem_prod.mp (l e)
  exact ⟨i,j,rel_mem.mpr ⟨j,sub e,e,x,B.transitive vy.1 k,rfl⟩⟩

include B in
theorem StepBound.small_sets (v : StepBound M V T)
    (xr : X ∈ M) (k : Below M X T) (_hm : H ∈ M) (b : Below M H V) :
    ∃ Y ∈ M, Below M Y T ∧ ∀ S ∈ M, S ⊆ X → Below M S H → S ∈ Y := by
  obtain ⟨W,p⟩ := B.space.power xr
  let Y := ZFSet.sep (fun S => Width M S V) W
  have m := v.base.mem
  have ym : Y ∈ M := B.sep p.1 (by unfold Width Coding; internal_def)
  refine ⟨Y,ym,v.subsets B xr ym m (B.idBound m) k ?_,?_⟩
  · intro S u
    obtain ⟨a,w⟩ := mem_sep.mp u
    obtain ⟨sm,s⟩ := (p.2 _).mp a
    exact ⟨s,B.decode_width sm m v.base.inf.1.1 w⟩
  intro S sm s u
  obtain ⟨F,f,d⟩ := B.compose sm m u b
  exact mem_sep.mpr ⟨(p.2 _).mpr ⟨sm,s⟩,F,f,B.coding m d⟩

end IU1634.Internal
