import GraphTableFunction1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {b S C L R T H A D : ZFSet.{u}}
    (a : CodingFrame M b S C L R)

def SequenceAt (b A i s : ZFSet.{u}) :=
  ∀ n ∈ omega, ∀ x ∈ b, (pair n x ∈ s ↔ pair (pair i n) x ∈ A)

include U in
theorem at_sequence (bm : b ∈ M) (wm : omega ∈ M) (am : A ∈ M)
    (k : IsFunc (prod b omega) b A) (s : Sequences M omega b S) {i} (l : i ∈ b) :
    ∃ f ∈ S, SequenceAt b A i f ∧ ∀ g ∈ S, SequenceAt b A i g → f = g := by
  let f := relation omega b (fun n x => pair (pair i n) x ∈ A)
  have p := two am (U.down bm l)
  have t := (p.cons bm).cons wm
  have m : f ∈ M := relation_mem U wm bm p (by space_def U t)
  have fn : IsFunc omega b f := by
    refine ⟨fun _ a => (mem_sep.mp a).1,?_⟩
    intro n v
    obtain ⟨x,d,_⟩ := k.2 _ (pair_mem_prod.mpr ⟨l,v⟩)
    exact ⟨_,rel_mem.mpr ⟨v,(pair_mem_prod.mp (k.1 d)).2,d⟩,
      fun _ u => func_single k (rel_mem.mp u).2.2 d⟩
  refine ⟨f,(s.2 _).mpr ⟨m,fn⟩,fun _ a _ c => rel_mem.trans (by simp [a,c]),?_⟩
  intro g h e
  apply ZFSet.ext
  intro z
  constructor
  · intro r
    obtain ⟨n,a,x,c,rfl⟩ := mem_prod.mp (fn.1 r)
    exact (e _ a _ c).mpr (rel_mem.mp r).2.2
  intro r
  obtain ⟨n,a,x,c,rfl⟩ := mem_prod.mp (((s.2 _).mp h).2.1 r)
  exact rel_mem.mpr ⟨a,c,(e _ a _ c).mp r⟩

include U a in
theorem left_frame (bm : b ∈ M) (wm : omega ∈ M) (lm : L ∈ M) (tm : T ∈ M)
    (tag : Tagging b H T) (am : A ∈ M) (h : IsFunc (prod b omega) b A) :
    ∃ F ∈ M, IsFunc b b F ∧ ∀ i u, pair i u ∈ F →
      ∃ x ∈ b, ∃ s ∈ S, pair i x ∈ T ∧ pair (pair x s) u ∈ L ∧ SequenceAt b A i s := by
  let F := relation b b (fun i u => ∃ x ∈ b, ∃ s ∈ S, pair i x ∈ T ∧
    pair (pair x s) u ∈ L ∧ SequenceAt b A i s)
  have p := (((two tm lm).cons am).cons wm).cons a.words.1
  have v := (p.cons bm).cons bm
  have fm : F ∈ M := relation_mem U bm bm p (by unfold SequenceAt; space_def U v)
  refine ⟨_,fm,⟨fun _ m => (mem_sep.mp m).1,?_⟩,fun _ _ e => (rel_mem.mp e).2.2⟩
  intro i k
  obtain ⟨x,l,_⟩ := tag.1.2 _ k
  have t := (pair_mem_prod.mp (tag.1.1 l)).2
  obtain ⟨s,u,z,j⟩ := at_sequence U bm wm am h a.words k
  obtain ⟨y,r,_⟩ := a.first.1.2 _ (pair_mem_prod.mpr ⟨t,u⟩)
  refine ⟨_,rel_mem.mpr ⟨k,(pair_mem_prod.mp (a.first.1.1 r)).2,x,t,s,u,l,r,z⟩,?_⟩
  intro y' m
  obtain ⟨_,_,_,_,_,v,p,o,g⟩ := rel_mem.mp m
  obtain rfl := func_single tag.1 p l
  obtain rfl := j _ v g
  exact func_single a.first.1 o r

include U a in
theorem right_frame (bm : b ∈ M) (rm : R ∈ M) (tm : T ∈ M)
    (tag : Tagging b H T) (dm : D ∈ M) (h : IsFunc b b D) :
    ∃ F ∈ M, IsFunc b b F ∧ ∀ j v, pair j v ∈ F →
      ∃ x ∈ b, ∃ y ∈ b, pair j x ∈ T ∧ pair j y ∈ D ∧ pair (pair x y) v ∈ R := by
  let F := relation b b (fun j v => ∃ x ∈ b, ∃ y ∈ b,
    pair j x ∈ T ∧ pair j y ∈ D ∧ pair (pair x y) v ∈ R)
  have p := (two tm rm).cons dm
  have v := (p.cons bm).cons bm
  have m : F ∈ M := relation_mem U bm bm p (by space_def U v)
  refine ⟨_,m,⟨fun _ t => (mem_sep.mp t).1,?_⟩,fun _ _ t => (rel_mem.mp t).2.2⟩
  intro j l
  obtain ⟨x,t,_⟩ := tag.1.2 _ l
  obtain ⟨y,s,_⟩ := h.2 _ l
  have xv := (pair_mem_prod.mp (tag.1.1 t)).2
  have yv := (pair_mem_prod.mp (h.1 s)).2
  obtain ⟨z,q,_⟩ := a.second.1.2 _ (pair_mem_prod.mpr ⟨xv,yv⟩)
  refine ⟨_,rel_mem.mpr ⟨l,(pair_mem_prod.mp (a.second.1.1 q)).2,x,xv,y,yv,t,s,q⟩,?_⟩
  intro u k
  obtain ⟨_,_,_,_,_,_,t',s',q'⟩ := rel_mem.mp k
  obtain rfl := func_single tag.1 t' t
  obtain rfl := func_single h s' s
  exact func_single a.second.1 q' q

end IU1634.Internal
