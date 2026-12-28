import GraphShadow1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t q p f r u J F X A D O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t)

def AheadOf (M b p q : ZFSet.{u}) := ∃ z ∈ M, Shadow M q z ∧ TopBelow M b (pair ∅ p) z

include B in
theorem ahead_lower (h : AheadOf M b p r) (l : UnderBase M P.locked.orderCode q p) :
    FrontTop M b q r := by
  obtain ⟨z,m,t,f⟩ := h
  obtain ⟨s,u,w,a⟩ := l
  have e := B.transitive B.nat omega_zero
  exact ⟨_,B.space.pairing e u,_,m,⟨_,u,w,rfl⟩,t,(shadow_below B (P := P) a).trans f⟩

theorem UnderBase.lower (h : UnderBase M P.locked.orderCode p q)
    (g : pair q r ∈ P.locked.orderCode) : UnderBase M P.locked.orderCode p r := by
  obtain ⟨_,m,t,u⟩ := h
  exact ⟨_,m,t,order_mid P.locked u g⟩

include B in
theorem UnderBase.extend (h : UnderBase M P.locked.orderCode p q)
    (g : pair r p ∈ C.graph.orderCode) : UnderBase M P.locked.orderCode r q := by
  obtain ⟨u,w⟩ := pair_mem_prod.mp (C.graph.order_sub g)
  obtain ⟨_,_,_,_,rfl,f⟩ := graph_view C u
  obtain ⟨_,_,_,_,rfl,k⟩ := graph_view C w
  obtain ⟨_,_,⟨_,_,a⟩,l⟩ := h
  obtain ⟨rfl,_⟩ := pair_inj.mp a
  exact ⟨_,f.base_mem,⟨_,B.space.pairing (B.space.pairing f.dom f.edges) f.entries.1,rfl⟩,
    order_mid P.locked (graph_le C g).1 l⟩

include B v in
theorem graph_roof (j : P.locked.Conditions)
    (dm : AtMost M a D) (u : D ⊆ C.graph.carrier)
    (w : ∀ p ∈ D, ∀ q ∈ D, FrontTop M b p q ∨ FrontTop M b q p)
    (base : ∀ p ∈ D, UnderBase M P.locked.orderCode p j.val) :
    ∃ q : P.locked.Conditions, P.locked.le q j ∧ ∀ p ∈ D, AheadOf M b q.val p := by
  have m := dm.1
  have n := P.full.carrier_mem
  have z := B.transitive B.nat omega_zero
  let R := relation D P.full.carrier (Shadow M)
  have rm : R ∈ M := by
    apply B.rel m n
    simp only [Shadow,Part]
    internal_def
  let Y := ZFSet.sep (fun y => ∃ p ∈ M, pair p y ∈ R) P.full.carrier
  have ym : Y ∈ M := B.sep n (by internal_def)
  have y (x) (e : x ∈ Y) : ∃ p ∈ D, Shadow M p x := by
    obtain ⟨_,p,_,a⟩ := mem_sep.mp e
    exact ⟨p,(rel_mem.mp a).1,(rel_mem.mp a).2.2⟩
  have k : AtMost M a Y := ⟨ym,B.image_bound (v.steps B).2.1.base m ym rm dm.2
    (fun _ _ _ a b => (Shadow.unique (rel_mem.mp a).2.2 (rel_mem.mp b).2.2))
    (by
      intro x e
      obtain ⟨p,q,t⟩ := y _ e
      exact ⟨_,q,rel_mem.mpr ⟨q,(mem_sep.mp e).1,t⟩⟩)⟩
  obtain ⟨t,l,g⟩ := top_fusion B v (P.last.pack (P.emptyLeft B) j) k
    (fun _ e => (mem_sep.mp e).1) (by
      intro a i b l
      obtain ⟨_,p,f⟩ := y _ i
      obtain ⟨_,q,h⟩ := y _ l
      exact (w _ p _ q).imp (fun a => a.at_shadow f h) (fun a => a.at_shadow h f)) (by
      intro a i
      obtain ⟨_,p,_,_,t,rfl⟩ := y _ i
      obtain ⟨_,_,k,l⟩ := base _ p
      obtain rfl := part_unique t k
      exact shadow_below B (P := P) l)
  obtain ⟨x,q,rfl⟩ := P.last.unpack t
  refine ⟨q,((P.last.order _ _ _ _).mp l).2,?_⟩
  intro p i
  obtain ⟨v,c,f⟩ := shadow_exists B (C := C) (u i)
  exact ⟨_,B.transitive n c,f,change_left (g _ (mem_sep.mpr ⟨c,_,B.transitive m i,
    rel_mem.mpr ⟨i,c,f⟩⟩)) z⟩

end IU1634.Internal
