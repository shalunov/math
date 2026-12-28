import PlainSecond1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t A R D S K W i p : ZFSet.{u}} {P : Plain M a b c}

include B in
theorem AtMost.insert (h : AtMost M K D) (s : Square M K) (u : i ∈ M) :
    AtMost M K (insert i D) := by
  rw [insert_eq]
  have z : AtMost M K {i} := ⟨singleton_in B.space u,B.singleton_bound s u⟩
  exact z.sum B h s

include B in
theorem missing_point (v : StepBound M a b) (m : AtMost M a W) :
    ∃ x ∈ b, x ∉ W := by
  by_contra k
  have s : b ⊆ W := fun x u => Classical.byContradiction fun n => k ⟨x,u,n⟩
  exact v.next.2.1.2 _ v.next.1 (m.subset B v.base.mem v.mem s).2

include B in
theorem one_row (v : StepBound M a b) (cm : c ∈ M) (u : i ∈ c)
    (w : AtMost M a W) (sub : W ⊆ K) :
    Tier M c K b {i} (prod {i} W) := by
  have m := B.transitive cm u
  refine ⟨fun _ t => (mem_singleton.mp t).symm ▸ u,⟨_,v.next.1,B.singleton_bound v.base m⟩,
    ?_,?_⟩
  · intro z e
    obtain ⟨_,j,_,k,rfl⟩ := mem_prod.mp e
    exact pair_mem_prod.mpr ⟨j,sub k⟩
  exact fun _ j => ⟨W,w.1,sub,⟨_,v.next.1,w.2⟩,fun _ _ =>
    (pair_mem_prod.trans (and_iff_right j)).symm⟩

include B in
theorem Form.fresh (v : Levels M l a b c t) (h : Form P p A R D S)
    (u : i ∈ c) (e : i ∉ A) (w : AtMost M a W) (sub : W ⊆ b) :
    ∃ Y Z, Form P p Y Z D S ∧ Locks b Y Z A R ∧ i ∈ Y ∧ ∀ x ∈ W, pair i x ∈ Z := by
  have k := (v.steps B).2.1
  have im := singleton_in B.space (B.transitive v.third.1 u)
  have g := one_row B k v.third.1 u w sub
  have t : SamePayload b A R {i} (prod {i} W) :=
    fun _ a j => (e (mem_singleton.mp j ▸ a)).elim
  have z := merge_tiers B k h.outer im h.first g t
  exact ⟨_,_,⟨h.add,B.space.union h.outer im,B.space.union h.top (B.space.prod im w.1),
    h.inner,h.thin,z,h.second,fun _ a => mem_union.mpr (.inl (h.agrees a))⟩,
    (t.locks h.first.2.2.1 g.2.2.1).1,mem_union.mpr (.inr (mem_singleton.mpr rfl)),
    fun _ a => mem_union.mpr (.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,a⟩))⟩

variable {F : ZFSet.{u}}

include B in
theorem fresh_in_pool (v : StepBound M b c) (m : AtMost M b W)
    (fm : F ∈ M) (f : Injects (prod c c) c F) (u : i ∈ c) :
    ∃ j ∈ c, ∃ x ∈ c, pair (pair i j) x ∈ F ∧ x ∉ W := by
  by_contra no
  have im := B.transitive v.mem u
  let L := relation c W (fun j x => ∃ z ∈ M, z = pair i j ∧ pair z x ∈ F)
  have lm : L ∈ M := B.rel v.mem m.1 (by internal_def)
  apply v.next.2.1.2 _ v.next.1
  refine B.compose v.mem v.base.mem ⟨L,lm,⟨fun _ t => (mem_sep.mp t).1,?_⟩,?_⟩ m.2
  · intro j e
    obtain ⟨x,g,_⟩ := f.1.2 _ (pair_mem_prod.mpr ⟨u,e⟩)
    have s : x ∈ W := Classical.byContradiction fun n =>
      no ⟨_,e,x,(pair_mem_prod.mp (f.1.1 g)).2,g,n⟩
    refine ⟨_,rel_mem.mpr ⟨e,s,_,B.space.pairing im (B.transitive v.mem e),rfl,g⟩,?_⟩
    intro y t
    obtain ⟨_,_,_,_,rfl,k⟩ := rel_mem.mp t
    exact func_single f.1 k g
  intro j k x l n
  obtain ⟨_,_,_,_,rfl,m⟩ := rel_mem.mp l
  obtain ⟨_,_,_,_,rfl,o⟩ := rel_mem.mp n
  exact (pair_inj.mp (f.2 _ _ _ m o)).2

end IU1634.Internal
