import DisjointLabels1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {b L R H W Y : ZFSet.{u}}

def GraphUniversal (N b H : ZFSet.{u}) :=
  H ∈ N ∧ Simple b H ∧ ∀ E ∈ N, Simple b E → ∃ F ∈ N, Injects b b F ∧
    ∀ x ∈ b, ∀ y ∈ b, ∀ u v, pair x u ∈ F → pair y v ∈ F →
      (pair x y ∈ E ↔ pair u v ∈ H)

def CrossEdge (b Y L R W x y : ZFSet.{u}) :=
  ∃ i ∈ b, ∃ j ∈ b, ∃ n ∈ omega, pair (pair i n) x ∈ L ∧ pair j y ∈ R ∧
    ∃ z ∈ Y, pair (pair i j) z ∈ W ∧ n ∈ z

def bipartite (b Y L R W : ZFSet.{u}) :=
  relation b b (fun x y => CrossEdge b Y L R W x y ∨ CrossEdge b Y L R W y x)

include U in
theorem bipartite_in (bm : b ∈ M) (om : omega ∈ M) (lm : L ∈ M) (rm : R ∈ M)
    (ym : Y ∈ M) (wm : W ∈ M) : bipartite b Y L R W ∈ M := by
  have p := (((two lm rm).cons om).cons ym).cons wm
  have a := (p.cons bm).cons bm
  have d : relation b b (CrossEdge b Y L R W) ∈ M := relation_mem U bm bm p
    (by unfold CrossEdge; space_def U a)
  let E := relation b b (CrossEdge b Y L R W)
  let F := relation b b (fun x y => pair x y ∈ E ∨ pair y x ∈ E)
  have k := two d d
  have s := (k.cons bm).cons bm
  have fm : F ∈ M := relation_mem U bm bm k (by space_def U s)
  have eq : bipartite b Y L R W = F := by
    unfold bipartite
    apply ZFSet.ext
    intro z
    constructor
    · intro h
      obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
      exact rel_mem.mpr ⟨i,j,(rel_mem.mp h).2.2.imp (fun e => rel_mem.mpr ⟨i,j,e⟩)
        (fun e => rel_mem.mpr ⟨j,i,e⟩)⟩
    intro h
    obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
    exact rel_mem.mpr ⟨i,j,(rel_mem.mp h).2.2.imp (fun e => (rel_mem.mp e).2.2)
      (fun e => (rel_mem.mp e).2.2)⟩
  exact eq.symm ▸ fm

theorem bipartite_simple (s : Sides b L R) : Simple b (bipartite b Y L R W) := by
  unfold bipartite
  refine ⟨fun _ m => mem_prod.mp (mem_sep.mp m).1,?_⟩
  intro x i
  constructor
  · intro m
    obtain ⟨_,_,_,_,_,_,u,v,_⟩ := ((rel_mem.mp m).2.2).elim id id
    exact s.apart _ _ _ u v
  intro y j
  exact ⟨fun h => rel_mem.mpr ⟨j,i,(rel_mem.mp h).2.2.symm⟩,
    fun h => rel_mem.mpr ⟨i,j,(rel_mem.mp h).2.2.symm⟩⟩

theorem bipartite_read (s : Sides b L R) (w : IsFunc (prod b b) Y W) {i j n x y z}
    (r : pair (pair i n) x ∈ L) (t : pair j y ∈ R) (u : pair (pair i j) z ∈ W) :
    pair x y ∈ bipartite b Y L R W ↔ n ∈ z := by
  obtain ⟨q,l⟩ := pair_mem_prod.mp (s.left.1.1 r)
  obtain ⟨a,b⟩ := pair_mem_prod.mp q
  obtain ⟨c,d⟩ := pair_mem_prod.mp (s.right.1.1 t)
  constructor
  · intro m
    rcases (rel_mem.mp m).2.2 with m|m
    · obtain ⟨_,_,_,_,_,_,r',t',_,_,g,h⟩ := m
      obtain ⟨rfl,rfl⟩ := pair_inj.mp (s.left.2 _ _ _ r' r)
      obtain rfl := s.right.2 _ _ _ t' t
      exact func_single w g u ▸ h
    obtain ⟨_,_,_,_,_,_,r',_⟩ := m
    exact (s.apart _ _ _ r' t).elim
  exact fun e => rel_mem.mpr ⟨l,d,.inl ⟨_,a,_,c,_,b,r,t,_,(pair_mem_prod.mp (w.1 u)).2,u,e⟩⟩


include U in
theorem graph_bits (bm : b ∈ M) (om : omega ∈ M) (lm : L ∈ M) (rm : R ∈ M)
    (ym : Y ∈ M) (wm : W ∈ M) (s : Sides b L R) (w : IsFunc (prod b b) Y W)
    (g : GraphUniversal M b H) :
    ∃ A ∈ M, ∃ D ∈ M, IsFunc (prod b omega) b A ∧ IsFunc b b D ∧
      ∀ i j n x y z, pair (pair i n) x ∈ A → pair j y ∈ D → pair (pair i j) z ∈ W →
        (pair x y ∈ H ↔ n ∈ z) := by
  obtain ⟨P,pm,f,u⟩ := g.2.2 _ (bipartite_in U bm om lm rm ym wm) (bipartite_simple s)
  obtain ⟨A,am,a,q⟩ := comp_map U (U.prod bm om) bm bm lm pm s.left.1 f.1
  obtain ⟨D,dm,d,r⟩ := comp_map U bm bm bm rm pm s.right.1 f.1
  refine ⟨A,am,D,dm,a,d,?_⟩
  intro i j n x y z l k b
  obtain ⟨x',t,_⟩ := s.left.1.2 _ (pair_mem_prod.mp (a.1 l)).1
  obtain ⟨y',e,_⟩ := s.right.1.2 _ (pair_mem_prod.mp (d.1 k)).1
  have m := (pair_mem_prod.mp (s.left.1.1 t)).2
  have h := (pair_mem_prod.mp (s.right.1.1 e)).2
  obtain ⟨p,w',_⟩ := f.1.2 _ m
  obtain ⟨p',h',_⟩ := f.1.2 _ h
  obtain rfl := func_single a l (q _ _ _ t w')
  obtain rfl := func_single d k (r _ _ _ e h')
  exact (u _ m _ h _ _ w' h').symm.trans (bipartite_read s w t e b)

end IU1634.Internal
