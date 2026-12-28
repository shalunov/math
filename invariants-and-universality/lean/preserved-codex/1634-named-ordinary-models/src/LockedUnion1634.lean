import LockedFamily1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {T V K S I F : ZFSet.{u}}
    (h : RowFamily M T V K I F)
include B h

theorem RowFamily.fibres (v : StepBound M S K) (t : Ranked M T) (w : Ranked M V)
    (k : Below M I S) :
    Fibres M V K (AllRows M T I F) (AllPoints M T V I F) := by
  intro i o
  have it := (mem_sep.mp o).1
  have im := B.transitive t.1 it
  have m := h.points_in B t.1 w.1
  have f := h.map
  have a := h.index
  let A := ZFSet.sep (fun x => pair i x ∈ AllPoints M T V I F) V
  have am : A ∈ M := B.sep w.1 (by internal_def)
  have sub : A ⊆ V := fun _ g => (mem_sep.mp g).1
  have lm : relation I V (HoldsPoint M F i) ∈ M := B.rel a w.1
    (by unfold HoldsPoint AtTier; internal_def)
  have r := v.base.rank v.base.mem (B.idBound v.base.mem)
  refine ⟨A,am,sub,⟨S,v.next.1,v.base.union B w.1 a lm (Ranked.mul B w r) k ?_ am sub ?_⟩,
    fun _ e => mem_sep.trans (and_iff_right e)⟩
  · intro p u
    obtain ⟨D,_,R,_,b,_,_,s,c⟩ := h.total p u
    by_cases j : i ∈ D
    · obtain ⟨Y,ym,e,y,q⟩ := c i j
      refine ⟨Y,ym,e,v.reduce B ym y,?_⟩
      intro x l z
      obtain ⟨_,_,_,_,_,_,b',d⟩ := rel_mem.mp z
      exact (q x l).mpr ((h.unique b' b).2 ▸ d)
    have z := B.transitive B.nat omega_zero
    refine ⟨∅,z,null_sub _,B.below_sub z v.base.mem (null_sub _),?_⟩
    intro x _ l
    obtain ⟨_,_,_,_,_,_,b',d⟩ := rel_mem.mp l
    rw [(h.unique b' b).2] at d
    exact (j (pair_mem_prod.mp (s d)).1).elim
  intro x l
  obtain ⟨u,q⟩ := mem_sep.mp l
  obtain ⟨_,_,_,_,p,e⟩ := rel_mem.mp q
  exact ⟨_,p,rel_mem.mpr ⟨p,u,e⟩⟩

theorem RowFamily.tier (v : StepBound M S K) (t : Ranked M T) (w : Ranked M V)
    (k : Below M I S) :
    Tier M T V K (AllRows M T I F) (AllPoints M T V I F) := by
  refine ⟨fun _ g => (mem_sep.mp g).1,h.rows_small B v t k,?_,h.fibres B v t w k⟩
  intro z m
  unfold AllPoints relation at m
  obtain ⟨_,i,j,x,y,rfl,p,a,u,d,dm,r,rm,e,l⟩ := mem_sep.mp m
  exact pair_mem_prod.mpr ⟨mem_sep.mpr ⟨j,p,a,u,d,dm,r,rm,e,
    (pair_mem_prod.mp ((h.get u e).2.2.1 l)).1⟩,y⟩

theorem RowFamily.includes {p d r} (u : p ∈ I) (dm : d ∈ M) (rm : r ∈ M)
    (e : AtTier M F p d r) : d ⊆ AllRows M T I F ∧ r ⊆ AllPoints M T V I F := by
  have k := h.get u e
  have m := B.transitive h.index u
  refine ⟨fun _ j => mem_sep.mpr ⟨k.1 j,p,m,u,d,dm,r,rm,e,j⟩,?_⟩
  intro z l
  obtain ⟨i,a,x,b,rfl⟩ := mem_prod.mp (k.2.2.1 l)
  exact rel_mem.mpr ⟨k.1 a,b,p,m,u,d,dm,r,rm,e,l⟩

theorem RowFamily.locks {p d r} (u : p ∈ I) (dm : d ∈ M) (rm : r ∈ M)
    (e : AtTier M F p d r) : Locks V (AllRows M T I F) (AllPoints M T V I F) d r := by
  obtain ⟨a,b⟩ := h.includes B u dm rm e
  refine ⟨a,b,fun i j x t ne y v => ⟨?_,fun z => ⟨b z.1,b z.2⟩⟩⟩
  rintro ⟨l,q⟩
  obtain ⟨_,_,p₁,_,u₁,_,_,_,_,e₁,l⟩ := rel_mem.mp l
  obtain ⟨_,_,p₂,_,u₂,_,_,_,_,e₂,q⟩ := rel_mem.mp q
  obtain ⟨s,su,_,_,_,_,se,k₁,k₂⟩ := h.direct _ u₁ _ u₂ e₁ e₂
  obtain ⟨_,_,_,_,_,_,_,z,w⟩ := h.direct p u s su e se
  exact (z.2.2 i j x t ne y v).mp ⟨w.2.1 (k₁.2.1 l),w.2.1 (k₂.2.1 q)⟩

end IU1634.Internal
