module
public import StrictBoundaryChart16
public import StrictDenseProjection14
@[expose] public section
noncomputable section
open Set Filter Topology OnePoint
namespace EAC.ResultI.Toric16
open StrictCone
variable {n d:ℕ} {W V:Set (Point n)} {R:Point n→Prop}

theorem embed_continuous : Continuous (embed (n:=n)) :=
  continuous_pi fun i=>OnePoint.continuous_coe.comp (continuous_apply i)
theorem embed_dense : DenseRange (embed (n:=n)) :=
  DenseRange.piMap fun _=>OnePoint.denseRange_coe

/-- Graph compactification of all the selected Laurent characters at once.
It separates values of indeterminate expressions 0/0 along the boundary. -/
def graphCompact (W:Set (Point n)) (A:Rows d n):Set ((Fin n→Line)×(Fin d→Line)) :=
  closure ((fun w=>(embed w.2,embed (monMap A w.2))) '' W)

theorem graphCompact_compact (W:Set (Point n)) (A:Rows d n): IsCompact (graphCompact W A) :=
  isClosed_closure.isCompact

theorem graph_projects_source (W:Set (Point n)) (A:Rows d n):
    Prod.fst '' graphCompact W A=compactify (Prod.snd '' W) := by
  have e:Prod.fst '' ((fun w=>(embed w.2,embed (monMap A w.2))) '' W)=embed '' (Prod.snd '' W) := by
    simp only [Set.image_image]
  refine (image_closure_subset_closure_image continuous_fst).trans (le_of_eq (congrArg closure e)) |>.antisymm ?_
  apply closure_minimal _ ((graphCompact_compact W A).image continuous_fst).isClosed
  rw [←e];exact image_mono subset_closure

/-- Arbitrary joint prescribed boundary values for a dominant Laurent
projection are attained on the SAME compactified graph of the original W.
Targets may include zero, infinity, and finite coordinates simultaneously. -/
theorem dominant_graph_onto (hc:ClosedG W) (ir:Irred W) (A:Rows d n)
    (dom:Dominant W (fun w=>monMap A w.2)) :
    Prod.snd '' graphCompact W A=univ := by
  have orig:Dense ((fun w=>monMap A w.2) '' W):=
    dense_dominant_signals hc ir (fun j=>character (A j)) dom
  have dense:Dense (embed '' ((fun w=>monMap A w.2) '' W)):=
    embed_dense.dense_image embed_continuous orig
  apply Set.eq_univ_of_forall
  intro z
  apply closure_minimal _ ((graphCompact_compact W A).image continuous_snd).isClosed (dense z)
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  exact ⟨_,subset_closure ⟨w,hw,rfl⟩,rfl⟩

/-- The same for coordinate values without enlarging the compactification. -/
theorem dominant_chart_onto (hc:ClosedG W) (ir:Irred W) (π:Fin d→Fin n)
    (dom:Dominant W (fun w=>w.2∘π)) :
    (fun z:Fin n→Line=>z∘π) '' compactify (Prod.snd '' W)=univ := by
  have orig:Dense ((fun w=>w.2∘π) '' W):=
    dense_dominant_signals hc ir (fun j=>raw (.inr (π j))) dom
  have dense:Dense (embed '' ((fun w=>w.2∘π) '' W)):=
    embed_dense.dense_image embed_continuous orig
  have co:Continuous (fun z:Fin n→Line=>z∘π):=continuous_pi fun j=>continuous_apply (π j)
  apply Set.eq_univ_of_forall;intro z
  apply closure_minimal _ ((compactify_compact _).image co).isClosed (dense z)
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  exact ⟨_,subset_closure ⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩

end EAC.ResultI.Toric16
end
