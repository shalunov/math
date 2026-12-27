import IU891ClassReadback

/-! Push physical classes forward by the unique native class of a member.
    The witness real is bound inside the predicate, never selected. -/
open IU823FO Classical InvariantsUniversality
open InvariantsUniversality.Internal884 (edge op_spec CodeAt MapOn Change)
open IU891.Cover
noncomputable section
open IU881
namespace IU891.CategoryBridge
universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 5500
variable {M : Model.{u}}

variable {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj}
variable {I d c x i : M.obj}

def memberClass (M : Model.{u}) (d q : M.obj) :=
  ∃ r : Real M, M.mem r.v d ∧ q = degree r

def imageClass (M : Model.{u}) (d : M.obj) := pick M.empty (memberClass M d)

theorem imageClassV (h : V A f) : V A (fun x => imageClass M (f x)) := by
  apply V.pick (r:=fun x => memberClass M (f x)) (V.const _)
  unfold memberClass
  apply D.exR
  exact (((RV.view (V.last _)).v).mem h.up.up).and
    ((V.last A).up.eq (V.degree (RV.view (V.last _))))

theorem imageClass_eq (r : Real M) (h : Internal884.DegreeOf r.v d) :
    imageClass M d = degree r := by
  apply pick_spec (p:=memberClass M d)
    ⟨r,Internal884.Column.degree_contains r.sub h,rfl⟩
  rintro q ⟨s,t,rfl⟩
  obtain ⟨_,e,u⟩ := (h _).mp t
  exact (degree_eq s r).mpr
    ⟨Simulation.computes_to_TLe e,Simulation.computes_to_TLe u⟩

theorem imageClass_mem (h : Internal884.Degree d) :
    M.mem (imageClass M d) (degrees M) := by
  obtain ⟨x,t,e⟩ := h
  rw [imageClass_eq ⟨x,t⟩ e]
  exact in_degrees _

theorem tuple_read (h : Internal884.DegreeTuple I d) (e : edge d i c) :
    read M d i = c :=
  pick_spec (p:=M.atPair d i) (edge_mem.mp e)
    (fun _ hy => h.2.2 _ _ _ (edge_mem.mpr hy) e)

def imageTuple (M : Model.{u}) (I d : M.obj) :=
  graphOn M I fun i => imageClass M (read M d i)

theorem imageTupleV (I : M.obj) (h : V A f) : V A (fun x => imageTuple M I (f x)) :=
  vgraph (V.const _) (imageClassV (h.up.rd (V.last A)))

theorem imageTuple_maps (h : Internal884.DegreeTuple I d) :
    Maps M I (degrees M) (imageTuple M I d) := by
  apply maps_graph (imageClassV ((V.const d).rd (V.root M)))
  intro j hj
  obtain ⟨y,hy⟩ := h.2.1 j hj
  rw [tuple_read h hy]
  exact imageClass_mem (Internal884.Graph.typed h hy).2

theorem imageTuple_mem (h : Internal884.DegreeTuple I d) :
    M.mem (imageTuple M I d) (vectors M I) :=
  (mem_vectors _ _).mpr (imageTuple_maps h)

theorem imageTuple_get (h : Internal884.DegreeTuple I d) (e : edge d i c) :
    read M (imageTuple M I d) i = imageClass M c := by
  have hi := (Internal884.Graph.typed h e).1
  change M.mem i I at hi
  unfold imageTuple
  rw [rd_graph (imageClassV ((V.const d).rd (V.root M))) hi,tuple_read h e]

theorem sample_eq {a : M.obj} (ha : lists M I a) (z : Real M)
    (sm : Internal884.Sample I a (physicalRows I z) d) :
    imageTuple M I d = vector M I a z := by
  apply maps_ext (imageTuple_maps sm.1) (vector_maps _ _ _)
  intro j hj
  obtain ⟨t,r,u,y,et,er,jn,dg,ey⟩ := sm.2 j hj
  have e := ((maps_edge ha.2).mp et).2
  have sub : M.sub t M.omega := e.symm ▸ (M.power_spec _ _).mp (ha.2.2 _ hj)
  let b : Real M := ⟨t,sub⟩
  have baseEq : view M (read M a j) = b := by rw [← e]; exact view_eq b
  rw [(physical_row_iff ha.1 z hj r).mp er] at jn
  rw [interleave_eq b _ jn] at dg
  rw [imageTuple_get sm.1 ey,vector_get a z hj,baseEq,imageClass_eq _ dg]

end IU891.CategoryBridge
