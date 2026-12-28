import StageFusion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t O H q d e r p : ZFSet.{u}} {P : Plain M a b c}
  {C : Comparison P O H} (s : LowerSigns P.locked c b O H)

include B s in
theorem GView.lower (h : GView C q d e r) (l : pair p q ∈ P.locked.orderCode) :
    GView C p d e r := by
  have m := (pair_mem_prod.mp (P.locked.order_sub l)).1
  refine ⟨m,h.dom,h.edges,h.graph,h.entries,(passes_iff B
    (P.locked.down P.locked.carrier_mem m) h.dom h.edges h.entries).mpr ?_⟩
  intro i im x xm w
  have a := (passes_iff B h.base_mem h.dom h.edges h.entries).mp h.law i im x xm w
  have u : Induces d e d e := ⟨fun _ t => t,fun _ _ _ _ => Iff.rfl⟩
  have k (y) := s (i := i) (x := x) (y := y) (s := Trunc M i r) h.dom h.edges
    (trunc_in B im h.entries.1) h.graph.1 h.graph.edges_sub
    (fun _ t => h.entries.2.1 ((trunc_cut M i r).1 t)) l u (fun _ t => t)
  exact ⟨(k x).1 a.1,fun _ ym t => (k _).2 (a.2 _ ym t)⟩

include B s in
theorem graph_projection (C : Comparison P O H) : Above P.locked C.graph := by
  constructor
  · intro x
    obtain ⟨q,d,e,r,t,h⟩ := graph_view C x.property
    exact ⟨⟨_,h.base⟩,_,B.space.pairing (B.space.pairing h.dom h.edges) h.entries.1,t⟩
  · intro x y p q t z a b l
    obtain ⟨_,_,_,_,_,_,_,_,u,w,k,_⟩ := (C.stage.order x y).mp l
    change pair p.val q.val ∈ P.locked.orderCode
    exact (pair_inj.mp (a.symm.trans u)).1.symm ▸ (pair_inj.mp (b.symm.trans w)).1.symm ▸ k
  intro x p q t a u
  obtain ⟨p',d,e,r,m,h⟩ := graph_view C x.property
  obtain ⟨i,rfl⟩ := pair_inj.mp (a.symm.trans m)
  subst p'
  have j := h.lower B s (p := q.val) u
  refine ⟨⟨_,j.valid⟩,?_,rfl⟩
  change pair (GData _ _ _ _) x.val ∈ C.graph.orderCode
  rw [m]
  exact gdata_order B j h u ⟨fun _ b => b,fun _ _ _ _ => Iff.rfl⟩ (fun _ a => a)

end IU1634.Internal
