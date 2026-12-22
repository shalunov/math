module
public import StrictPhysicalChowDegree16
public import StrictExactTropBox16
public import StrictFiniteComponents16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n d k:ℕ} {J:Type} [Fintype J] {W:Set (Point n)} {f:J→Vec n→ℂ}
theorem cone_box_trop (fib:Model W d) (c:SignedChart W (marks f) d):
    negativeImage (realRows (atlasOrder c)).toContinuousLinearMap ⊆ Trop W:=by
  intro v hv
  obtain ⟨M,est⟩:=cone_box c v hv
  apply boxLimits_subset_trop fib.closed
  filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (M/ε)] with t tp big
  obtain ⟨p,mem,bd⟩:=est t tp.le
  apply (box_iff fib.closed v ε t tp).mpr
  refine ⟨p,mem,fun i=>?_⟩
  have coord:= (norm_le_pi_norm (logvec p.2-t • v) i).trans bd
  change ‖logvec p.2 i-t*v i‖≤M at coord
  rw [Real.norm_eq_abs] at coord
  rw [div_sub' tp.ne',abs_div,abs_of_pos tp,div_le_iff₀ tp]
  nlinarith [((div_lt_iff₀ ep).mp big),abs_nonneg (logvec p.2 i-t*v i)]

theorem true_order_cones (m:Model W d):
    ∃B:Finset (Rows n d),Trop W=⋃A∈B,negativeImage (realRows A).toContinuousLinearMap:=by
  classical
  let f:Fin 0→Vec n→ℂ:=Fin.elim0
  have live(i:Fin n⊕Fin 0):∃p∈W,marks f i p.2≠0:=by
    cases i with
    | inl j=>obtain ⟨p,mem⟩:=m.irred.1;exact ⟨p,mem,m.closed.1 _ mem j⟩
    | inr j=>exact j.elim0
  obtain ⟨S,cov⟩:=global_signed_gen m (marks f) (fun i=>by cases i with | inl j=>exact .x j | inr j=>exact j.elim0) live
  refine ⟨S.image atlasOrder,Subset.antisymm ?_ ?_⟩
  · intro v h;obtain ⟨c,cs,vc⟩:=cone_cover m S cov v h
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image.mpr ⟨c,cs,rfl⟩,vc⟩
  · intro v h;obtain ⟨a,ma,va⟩:=mem_iUnion₂.mp h
    obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp ma
    exact cone_box_trop m c va

theorem projected_trop_closed (m:Model W d) (N:Space n→L[ℝ]Space k):IsClosed (N '' Trop W):=by
  obtain ⟨B,eq⟩:=true_order_cones m
  rw [eq,image_iUnion₂]
  apply isClosed_biUnion_finset;intro j _
  change IsClosed (N '' ((realRows j).toContinuousLinearMap '' _))
  rw [image_image]
  exact negativeImage_closed (N.comp (realRows j).toContinuousLinearMap)

theorem component_upper_at_ordinary {V W:Set (Point n)} {X:Set (Vec n)} {R}
    (surf:Surface V) (m:FiberModel V R W) (L:OrdLift16.OrdinaryLift V W X)
    (B:Freeze15.Rows.FullBlock L.physical (Freeze15.center L.v)) (F:OrdLift16.ResidualFrame L B)
    (D:PhysicalChow V B.L F.S):B.h+2+D.C.d≤n:=by
  obtain ⟨P,_,_,keep,_⟩:=L.displacing_projection B
  have sur:Function.Surjective (fun x:(realRows L.A).ker=>realRows B.L x.val):=by
    intro y;obtain ⟨x,hx⟩:=real_rank B.L B.rank y;exact ⟨P x,(keep x).trans hx⟩
  have live:(RegularFlat W L.A).Nonempty:=by
    by_contra h;have r:=L.contact.self_of_nhds
    rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at r;exact r
  exact D.degree_upper surf ((m.ranks _ B.L _).mp (Freeze15.flat_character_rank m.closed B.L L.A live sur))
end EAC.ResultI.Phase15
end

