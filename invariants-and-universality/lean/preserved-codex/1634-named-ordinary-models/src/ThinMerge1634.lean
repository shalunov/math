import IntersectionTests1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t D S E T D' S' : ZFSet.{u}}

theorem GridAgrees.symm (h : GridAgrees D S E T) : GridAgrees E T D S :=
  fun i l u x a b => (h i u l x b a).symm

theorem SharedLocks.symm (h : SharedLocks b D S E T) : SharedLocks b E T D S :=
  fun i l u j t w n x a => (h i u l j w t n x a).symm

theorem GridAgrees.locks (h : GridAgrees D S E T) (k : SharedLocks b D S E T)
    (v : T ⊆ prod E b) :
    Locks b (D ∪ E) (S ∪ T) D S := by
  refine ⟨fun _ a => mem_union.mpr (.inl a),fun _ a => mem_union.mpr (.inl a),?_⟩
  intro i u j w ne x a
  refine ⟨?_,fun l => ⟨mem_union.mpr (.inl l.1),mem_union.mpr (.inl l.2)⟩⟩
  rintro ⟨l,r⟩
  rcases mem_union.mp l with l|l <;> rcases mem_union.mp r with r|r
  · exact ⟨l,r⟩
  · exact ⟨l,(h j w (pair_mem_prod.mp (v r)).1 x ⟨i,l⟩ ⟨j,r⟩).mpr r⟩
  · exact ⟨(h i u (pair_mem_prod.mp (v l)).1 x ⟨j,r⟩ ⟨i,l⟩).mpr l,r⟩
  exact (k i u (pair_mem_prod.mp (v l)).1 j w (pair_mem_prod.mp (v r)).1 ne x a).mpr ⟨l,r⟩

include B in
theorem plain_tier (v : Levels M l a b c t) (dm : D ∈ M) (sm : S ∈ M)
    (em : E ∈ M) (tm : T ∈ M) (h : Tier M c b a D S) (k : Tier M c b a E T) :
    Tier M c b a (D ∪ E) (S ∪ T) := by
  have f := (v.steps B).1
  have r := v.bc B
  obtain ⟨m,g⟩ := tier_points B f r.2 r.1 dm sm h
  obtain ⟨n,j⟩ := tier_points B f r.2 r.1 em tm k
  have z := m.sum B n f.base
  have u := B.space.union dm em
  have w := B.space.union sm tm
  refine ⟨fun _ t => (mem_union.mp t).elim (fun p => h.1 p) (fun p => k.1 p),
    ⟨_,f.next.1,f.base.sum B dm em (f.reduce B dm h.2.1) (f.reduce B em k.2.1)⟩,?_,?_⟩
  · intro x t
    rcases mem_union.mp t with s|s
    · obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp (h.2.2.1 s)
      exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl a),b⟩
    obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp (k.2.2.1 s)
    exact pair_mem_prod.mpr ⟨mem_union.mpr (.inr a),b⟩
  intro i p
  have im := B.transitive u p
  let W := ZFSet.sep (fun x => pair i x ∈ S ∪ T) b
  have wm : W ∈ M := B.sep v.second.1 (by internal_def)
  have sub : W ⊆ Points M b S ∪ Points M b T := fun _ a =>
    mem_union.mpr ((mem_union.mp (mem_sep.mp a).2).imp (g _ _) (j _ _))
  exact ⟨W,wm,fun _ t => (mem_sep.mp t).1,⟨_,f.next.1,(z.subset B B.nat wm sub).2⟩,
    fun x w => mem_sep.trans (and_iff_right w)⟩

variable {p A R q C U : ZFSet.{u}} {P : Plain M a b c} (h : Form P p A R D S) (k : Form P q C U E T)

include B h k in
theorem Form.le (m : P.add.le ⟨_,h.add⟩ ⟨_,k.add⟩) (u : Locks b A R C U)
    (v : Locks b D S E T) :
    P.full.le ⟨_,h.mem⟩ ⟨_,k.mem⟩ := by
  have y := (pair_mem_prod.mp (P.last.carrier ▸ h.mem :
    pair p (pair (pair A R) (pair D S)) ∈ prod P.add.carrier P.locked.carrier)).2
  have z := (pair_mem_prod.mp (P.last.carrier ▸ k.mem :
    pair q (pair (pair C U) (pair E T)) ∈ prod P.add.carrier P.locked.carrier)).2
  apply (P.last.order ⟨_,h.add⟩ ⟨_,k.add⟩ ⟨_,y⟩ ⟨_,z⟩).mpr
  exact ⟨m,(P.q.order _ _).mpr
    ⟨_,B.space.pairing h.outer h.top,_,B.space.pairing h.inner h.thin,
      _,B.space.pairing k.outer k.top,_,B.space.pairing k.inner k.thin,rfl,rfl,
      ⟨_,h.outer,_,h.top,_,k.outer,_,k.top,rfl,rfl,u⟩,
      ⟨_,h.inner,_,h.thin,_,k.inner,_,k.thin,rfl,rfl,v⟩⟩⟩


theorem locks_id (b D S : ZFSet.{u}) : Locks b D S D S :=
  ⟨fun _ i => i,fun _ i => i,fun _ _ _ _ _ _ _ => Iff.rfl⟩

include B h k in
theorem Form.merge (v : Levels M l a b c t) (u : Locks b A R C U)
    (g : GridAgrees D S E T) (l : SharedLocks b D S E T)
    (m : ¬ Clash (p : Set ZFSet.{u}) (q : Set ZFSet.{u})) :
    ∃ w : P.full.Conditions, P.full.le w ⟨_,h.mem⟩ ∧ P.full.le w ⟨_,k.mem⟩ := by
  obtain ⟨r,x,y⟩ := IsCohen.merge B P.reals ⟨_,h.add⟩ ⟨_,k.add⟩ m
  have w : Form P r.val A R (D ∪ E) (S ∪ T) :=
    ⟨r.property,h.outer,h.top,B.space.union h.inner k.inner,B.space.union h.thin k.thin,
      h.first,plain_tier B v h.inner h.thin k.inner k.thin h.second k.second,
      fun _ t => (mem_union.mp t).elim (fun t => h.agrees t) (fun t => u.2.1 (k.agrees t))⟩
  have e := g.symm.locks l.symm h.second.2.2.1
  rw [show E ∪ D = D ∪ E by ext; simp [or_comm],show T ∪ S = S ∪ T by ext; simp [or_comm]] at e
  exact ⟨⟨_,w.mem⟩,w.le B h x (locks_id _ _ _) (g.locks l k.second.2.2.1),w.le B k y u e⟩

end IU1634.Internal
