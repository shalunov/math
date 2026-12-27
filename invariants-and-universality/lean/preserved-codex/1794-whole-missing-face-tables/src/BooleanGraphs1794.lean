import CohenConclusion1794

/-! The old partition object counts the graphs of the actual disjoint families of Boolean values whose join is one, with empty cuts for zero entries. -/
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

def PieceGraph (e : Presentation P B) (k : P → Obj.{u}) (v : I → Obj.{u})
    (C K F : Obj.{u}) (u : IU1632.Index B I) :=
  (∀ z ∈ F, ∃ p ∈ C, ∃ y ∈ K, z.Equiv (pairSet p y)) ∧
  ∀ p j, pairSet (k p) (v j) ∈ F ↔ e.image p ≤ u.piece j

def OldPartitionCount (e : Presentation P B) (k : P → Obj.{u}) (v : I → Obj.{u})
    (V C K : Obj.{u}) :=
  ∃ D ∈ V, (∀ F ∈ V, F ∈ D ↔ ∃ u : IU1632.Index B I, PieceGraph e k v C K F u) ∧
    SetBijection V K D

theorem Context.graph_of_partition (l : Context V C R g e k) (d : DenseImages e)
    (a : Enumeration K v) (h : Partition C R K F) :
    ∃ u : IU1632.Index B I, PieceGraph e k v C K F u ∧
    ∀ j, u.piece j = joinCut e k F (v j) := by
  refine ⟨⟨fun j => joinCut e k F (v j),?_,?_⟩,
    ⟨h.1,fun p j => (l.part_iff h (a.inside j) p).symm⟩,fun _ => rfl⟩
  · apply top_unique
    apply d.below
    intro p _
    apply below_iff.mpr
    intro q _
    obtain ⟨_,hr,rq,_,hy,m⟩ := h.2.1.2.2 _ (l.o.inside q)
    obtain ⟨z,ez⟩ := (l.o.carrier _).mp hr
    obtain ⟨j,ej⟩ := (a.all _).mp hy
    exact ⟨z,(l.o.order z q).mp ((PSet.Mem.congr_left (pairSet_congr ez (.refl _))).mp rq),
      le_iSup_of_le j ((l.part_iff h (a.inside j) z).mpr
        ((PSet.Mem.congr_left (pairSet_congr ez ej)).mp m))⟩
  · intro i j hij
    apply disjoint_iff_inf_le.mpr
    apply d.below
    intro p hp
    exact (hij (a.inj i j (h.2.1.1 _ (l.o.inside p) _ (a.inside i) _ (a.inside j)
      ((l.part_iff h (a.inside i) p).mp (hp.trans inf_le_left))
      ((l.part_iff h (a.inside j) p).mp (hp.trans inf_le_right))))).elim

end IU1794.Extension.Internal.Ordinary.Total
end
