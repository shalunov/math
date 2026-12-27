import BooleanGraphs1794

/-! The ground cardinal law is equivalent to the internal count of the literal Boolean partitions. A Boolean family is old precisely when its incidence graph is old. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {I : Type (u+1)} {v : I → Obj.{u}}

theorem Context.partition_of_graph (l : Context V C R g e k)
    (a : Enumeration K v) {u : IU1632.Index B I} (h : PieceGraph e k v C K F u) :
    Partition C R K F := by
  have test (p : P) (j : I) {x y : Obj.{u}} (ex : x.Equiv (k p)) (ey : y.Equiv (v j)) :
      pairSet x y ∈ F ↔ e.image p ≤ u.piece j :=
    (PSet.Mem.congr_left (pairSet_congr ex ey)).trans (h.2 p j)
  refine ⟨h.1,⟨?_,?_,?_⟩,?_⟩
  · intro x hx y hy z hz t r
    obtain ⟨p,ep⟩ := (l.o.carrier _).mp hx
    obtain ⟨i,ei⟩ := (a.all _).mp hy
    obtain ⟨j,ej⟩ := (a.all _).mp hz
    have eq : i = j := by
      by_contra n
      exact (e.pos p).not_ge ((le_inf ((test _ _ ep ei).mp t) ((test _ _ ep ej).mp r)).trans
        (disjoint_iff_inf_le.mp (u.apart n)))
    subst j
    exact ei.trans ej.symm
  · intro x hx y hy t z hz r
    obtain ⟨p,ep⟩ := (l.o.carrier _).mp hx
    obtain ⟨q,eq⟩ := (l.o.carrier _).mp hz
    obtain ⟨i,ei⟩ := (a.all _).mp hy
    have m := (l.o.order q p).mp ((PSet.Mem.congr_left (pairSet_congr eq ep)).mp r)
    exact (test _ _ eq ei).mpr ((e.mono m).trans ((test _ _ ep ei).mp t))
  · intro x hx
    obtain ⟨p,ep⟩ := (l.o.carrier _).mp hx
    obtain ⟨i,q,m,t⟩ := pick_sup u.piece (show e.image p ≤ ⨆ i, u.piece i from
      u.total.symm ▸ le_top)
    exact ⟨_,l.o.inside q,(PSet.Mem.congr_left (pairSet_congr (.refl _) ep)).mpr
      ((l.o.order _ _).mpr m),_,a.inside i,(h.2 _ i).mpr t⟩
  · intro x hx y hy r
    obtain ⟨p,ep⟩ := (l.o.carrier _).mp hx
    obtain ⟨i,ei⟩ := (a.all _).mp hy
    apply (test _ _ ep ei).mpr
    apply below_iff.mpr
    intro q hq
    obtain ⟨_,hz,rq,t⟩ := r _ (l.o.inside q) ((PSet.Mem.congr_left
      (pairSet_congr (.refl _) ep)).mpr ((l.o.order _ _).mpr hq))
    obtain ⟨z,ez⟩ := (l.o.carrier _).mp hz
    exact ⟨z,(l.o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr ez (.refl _))).mp rq),
      (test _ _ ez ei).mp t⟩

theorem Context.old_partitions (l : Context V C R g e k) (d : DenseImages e)
    (a : Enumeration K v) : OldPartitionCount e k v V C K ↔ PartitionCount V C R K := by
  have law (F) : Partition C R K F ↔ ∃ u, PieceGraph e k v C K F u := by
    refine ⟨fun h => ?_,fun ⟨_,h⟩ => l.partition_of_graph a h⟩
    obtain ⟨_,t,_⟩ := l.graph_of_partition d a h
    exact ⟨_,t⟩
  exact ⟨fun ⟨_,hd,r,b⟩ => ⟨_,hd,fun _ h => (r _ h).trans (law _).symm,b⟩,
    fun ⟨_,hd,r,b⟩ => ⟨_,hd,fun _ h => (r _ h).trans (law _),b⟩⟩

end IU1794.Extension.Internal.Ordinary.Total
end
