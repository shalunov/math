import CohenBorel1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {a b c O H q d e r i j z : ZFSet.{u}} {P : Plain M a b c}
  {C : Comparison P O H} (B : Ground M l)

def GData (q d e r : ZFSet.{u}) := pair q (pair (pair d e) r)

structure GView (C : Comparison P O H) (q d e r : ZFSet.{u}) : Prop where
  base : q ∈ P.locked.carrier
  dom : d ∈ M
  edges : e ∈ M
  graph : Graph M b a d e
  entries : Support M c b a r
  law : Legal M O H q (pair d e) r

theorem GView.base_mem (h : GView C q d e r) : q ∈ M :=
  P.locked.down P.locked.carrier_mem h.base

theorem GView.valid (h : GView C q d e r) : GData q d e r ∈ C.graph.carrier :=
  (C.stage.cond _).mpr ⟨_,h.base,_,⟨_,h.dom,_,h.edges,rfl,h.graph⟩,_,h.entries,rfl,h.law⟩

theorem graph_view (C : Comparison P O H) (h : z ∈ C.graph.carrier) :
    ∃ q d e r, z = GData q d e r ∧ GView C q d e r := by
  obtain ⟨q,u,_,⟨d,m,e,n,rfl,g⟩,r,s,rfl,l⟩ := (C.stage.cond _).mp h
  exact ⟨q,d,e,r,rfl,u,m,n,g,s,l⟩

theorem data_inj {p d' e' r'} (h : GData q d e r = GData p d' e' r') :
    q = p ∧ d = d' ∧ e = e' ∧ r = r' := by
  obtain ⟨x,y⟩ := pair_inj.mp h
  obtain ⟨w,t⟩ := pair_inj.mp y
  exact ⟨x,(pair_inj.mp w).1,(pair_inj.mp w).2,t⟩

theorem graph_le {p d' e' r'} (C : Comparison P O H)
    (h : pair (GData q d e r) (GData p d' e' r') ∈ C.graph.orderCode) :
    pair q p ∈ P.locked.orderCode ∧ Induces d e d' e' ∧ r' ⊆ r := by
  obtain ⟨x,y⟩ := pair_mem_prod.mp (C.graph.order_sub h)
  obtain ⟨_,_,_,_,_,_,_,_,i,j,l,_,_,_,_,_,_,_,_,s,t,m,n⟩ :=
    (C.stage.order ⟨_,x⟩ ⟨_,y⟩).mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp i
  obtain ⟨rfl,rfl⟩ := pair_inj.mp j
  obtain ⟨rfl,rfl⟩ := pair_inj.mp s
  obtain ⟨rfl,rfl⟩ := pair_inj.mp t
  obtain ⟨_,_,_,_,_,_,_,_,s,t,g⟩ := m
  obtain ⟨rfl,rfl⟩ := pair_inj.mp s
  obtain ⟨rfl,rfl⟩ := pair_inj.mp t
  exact ⟨l,g,n⟩

include B in
theorem gdata_order {p d' e' r'} (u : GView C q d e r) (v : GView C p d' e' r')
    (l : pair q p ∈ P.locked.orderCode) (k : Induces d e d' e') (s : r' ⊆ r) :
    pair (GData q d e r) (GData p d' e' r') ∈ C.graph.orderCode := by
  have g := B.space.pairing u.dom u.edges
  have h := B.space.pairing v.dom v.edges
  have m := u.entries.1
  have n := v.entries.1
  exact (C.stage.order ⟨_,u.valid⟩ ⟨_,v.valid⟩).mpr
    ⟨_,u.base_mem,_,B.space.pairing g m,_,v.base_mem,_,B.space.pairing h n,rfl,rfl,l,
      _,g,_,m,_,h,_,n,rfl,rfl,
      ⟨_,u.dom,_,u.edges,_,v.dom,_,v.edges,rfl,rfl,k⟩,s⟩

end IU1634.Internal
