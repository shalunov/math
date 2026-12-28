import MaximalChain1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {K I X D : ZFSet.{u}}

include B in
theorem fibre_bound (k : Square M K) (i : AtMost M K I) (x : Ranked M X)
    (dm : D ∈ M) (sub : D ⊆ prod I X)
    (h : ∀ j ∈ I, ∀ E ∈ M, (∀ y, y ∈ E ↔ y ∈ X ∧ pair j y ∈ D) → Below M E K) :
    Below M D K := by
  have ik := k.rank i.1 i.2
  have r := Ranked.mul B ik x
  let L := relation I (prod I X) (fun j z => z ∈ D ∧ ∃ y ∈ M, z = pair j y)
  have lm : L ∈ M := B.rel i.1 r.1 (by internal_def)
  apply k.union B r.1 i.1 lm (Ranked.mul B r (k.rank k.mem (B.idBound k.mem))) i.2 _ dm sub
  · intro z t
    obtain ⟨j,u,y,w,e⟩ := mem_prod.mp (sub t)
    exact ⟨_,u,rel_mem.mpr ⟨u,sub t,t,y,B.transitive x.1 w,e⟩⟩
  intro j u
  have m := B.transitive i.1 u
  let E := ZFSet.sep (fun y => pair j y ∈ D) X
  have em : E ∈ M := B.sep x.1 (by internal_def)
  have z := h j u E em (fun _ => mem_sep)
  have sm := singleton_in B.space m
  refine ⟨_,B.space.prod sm em,?_,k.mul B sm em (B.singleton_bound k m) z,?_⟩
  · intro t a
    obtain ⟨_,b,_,l,rfl⟩ := mem_prod.mp a
    exact pair_mem_prod.mpr ⟨(mem_singleton.mp b).symm ▸ u,(mem_sep.mp l).1⟩
  intro t _ a
  obtain ⟨_,l,d,_,_,rfl⟩ := rel_mem.mp a
  exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,mem_sep.mpr ⟨(pair_mem_prod.mp l).2,d⟩⟩

include B in
theorem project_snd (k : Square M K) (im : I ∈ M) (xm : X ∈ M)
    (d : AtMost M K D) (sub : D ⊆ prod I X) :
    ∃ Y, AtMost M K Y ∧ Y ⊆ X ∧ ∀ y, y ∈ Y ↔ ∃ i ∈ I, pair i y ∈ D := by
  have dm := d.1
  let Y := ZFSet.sep (fun y => ∃ i ∈ M, pair i y ∈ D) X
  let L := relation D Y (fun z y => ∃ i ∈ M, z = pair i y)
  have ym : Y ∈ M := B.sep xm (by internal_def)
  have lm : L ∈ M := B.rel dm ym (by internal_def)
  refine ⟨Y,⟨ym,B.image_bound k dm ym lm d.2 ?_ ?_⟩,fun _ t => (mem_sep.mp t).1,?_⟩
  · intro _ _ _ a b
    obtain ⟨_,_,_,_,rfl⟩ := rel_mem.mp a
    obtain ⟨_,_,_,_,e⟩ := rel_mem.mp b
    exact (pair_inj.mp e).2
  · intro y u
    obtain ⟨_,i,m,t⟩ := mem_sep.mp u
    exact ⟨_,t,rel_mem.mpr ⟨t,u,i,m,rfl⟩⟩
  intro y
  constructor
  · intro t
    obtain ⟨_,i,_,g⟩ := mem_sep.mp t
    exact ⟨i,(pair_mem_prod.mp (sub g)).1,g⟩
  rintro ⟨i,u,e⟩
  exact mem_sep.mpr ⟨(pair_mem_prod.mp (sub e)).2,i,B.transitive im u,e⟩

end IU1634.Internal
