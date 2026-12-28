import StageLift1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z q d e r p f g u J F X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t)

def PriorSign (P : Plain M a b c) (J i x y z p : ZFSet.{u}) :=
  ∃ q d e r, p = GData q d e r ∧ Offered P J i x y z (Front M i q d e r)

theorem prior_sign_iff :
    PriorSign P J i x y z (GData q d e r) ↔ Offered P J i x y z (Front M i q d e r) := by
  refine ⟨?_,fun t => ⟨_,_,_,_,rfl,t⟩⟩
  rintro ⟨_,_,_,_,u,t⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj u
  exact t

include B in
theorem PriorSign.lower {p q : C.graph.Conditions} (ic : i ∈ M) (l : C.graph.le q p)
    (h : PriorSign P J i x y z p.val) : PriorSign P J i x y z q.val := by
  obtain ⟨_,_,_,_,a,t⟩ := graph_view C p.property
  obtain ⟨_,_,_,_,b,v⟩ := graph_view C q.property
  change pair q.val p.val ∈ C.graph.orderCode at l
  rw [a,b] at l
  rw [a,prior_sign_iff] at h
  rw [b,prior_sign_iff]
  obtain ⟨f,k,r⟩ := graph_le C l
  exact h.imp (fun h => h.monotone f k (trunc_mono M i r) v.dom v.edges
    (trunc_in B ic v.entries.1) B) (fun h => h.monotone f k (trunc_mono M i r) v.dom v.edges
    (trunc_in B ic v.entries.1) B)

include B v in
theorem ReadyAt.demand (s : LowerSigns P.locked c b O H) (h : ReadyAt C J i y z p)
    (ic : i ∈ c) (a' : x ∈ y) (w : GView C q d e r) (l : pair q p ∈ P.locked.orderCode) :
    ∃ u : C.graph.Conditions, pair u.val (GData q d e r) ∈ C.graph.orderCode ∧
      PriorSign P J i x y z u.val := by
  have f := w.front B v ic
  have under : UnderBase M P.locked.orderCode (Front M i q d e r) p :=
    ⟨q,w.base_mem,⟨_,B.space.pairing (B.space.pairing w.dom w.edges) f.entries.1,rfl⟩,l⟩
  obtain ⟨t,k,j,n⟩ := h x a' ⟨_,f.valid⟩ (Before.cut M i r).earlier under
  obtain ⟨a,b,c,u,eq,m⟩ := graph_view C t.property
  change pair t.val (Front M i q d e r) ∈ C.graph.orderCode at k
  rw [eq] at k j n
  obtain ⟨w',l',v'⟩ := graph_le C k
  have pr := m.before B j
  have g := w.reattach B v s m pr w' l' v'
  have union : Trunc M i (u ∪ r) = u := by
    apply ZFSet.ext
    intro Z
    constructor
    · intro s
      obtain ⟨h,_,jm,_,xm,rfl,t⟩ := mem_sep.mp s
      exact (mem_union.mp h).elim id (fun m => v' ((trunc_mem jm xm).mpr ⟨m,t⟩))
    intro t
    obtain ⟨j,_,x,_,rfl⟩ := mem_prod.mp (m.entries.2.1 t)
    obtain ⟨jm,xm⟩ := B.unpair (B.transitive m.entries.1 t)
    exact (trunc_mem jm xm).mpr ⟨mem_union.mpr (.inl t),pr _ jm _ xm t⟩
  refine ⟨⟨_,g.valid⟩,gdata_order B g w w' l' (fun _ t => mem_union.mpr (.inr t)),
    prior_sign_iff.mpr ?_⟩
  unfold Front
  rwa [union]

end IU1634.Internal
