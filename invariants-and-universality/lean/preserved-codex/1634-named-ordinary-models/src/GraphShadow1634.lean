import SourceCoverage1634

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

def Shadow (M p q : ZFSet.{u}) := ∃ z ∈ M, Part M true p z ∧ q = pair ∅ z

def FrontTop (M b p q : ZFSet.{u}) :=
  ∃ r ∈ M, ∃ s ∈ M, Shadow M p r ∧ Shadow M q s ∧ TopBelow M b r s

def RegularGraph (M p : ZFSet.{u}) := ∃ q ∈ M, Shadow M p q ∧ Normal M q

def Horizontals (C : Comparison P O H) :=
  ∀ D ∈ M, AntichainIn C.graph D → (∀ p ∈ D, RegularGraph M p) →
    (∀ p ∈ D, ∀ q ∈ D, FrontTop M b p q ∨ FrontTop M b q p) → Below M D a

theorem Shadow.unique {s} (h : Shadow M p r) (k : Shadow M p s) : r = s := by
  obtain ⟨_,_,a,rfl⟩ := h
  obtain ⟨_,_,b,rfl⟩ := k
  rw [part_unique a b]

theorem FrontTop.trans (h : FrontTop M b p q) (k : FrontTop M b q r) :
    FrontTop M b p r := by
  obtain ⟨_,m,_,_,a,b,l⟩ := h
  obtain ⟨_,_,_,n,c,d,t⟩ := k
  obtain rfl := b.unique c
  exact ⟨_,m,_,n,a,d,l.trans t⟩

theorem FrontTop.at_shadow {s} (h : FrontTop M b p q) (a : Shadow M p r) (d : Shadow M q s) :
    TopBelow M b r s := by
  obtain ⟨_,_,_,_,x,y,t⟩ := h
  rwa [← a.unique x,← d.unique y] at t

def Plain.emptyLeft (P : Plain M a b c) (B : Ground M l) : P.add.Conditions :=
  ⟨_,P.reals.blank omega_closed (B.transitive B.nat omega_zero)⟩

include B in
theorem GView.shadow {d e r} (h : GView C q d e r) : Shadow M (GData q d e r) (pair ∅ q) :=
  ⟨_,h.base_mem,⟨_,B.space.pairing (B.space.pairing h.dom h.edges) h.entries.1,rfl⟩,rfl⟩

include B in
theorem shadow_exists (h : p ∈ C.graph.carrier) :
    ∃ q ∈ P.full.carrier, Shadow M p q := by
  obtain ⟨q,_,_,_,rfl,f⟩ := graph_view C h
  exact ⟨_,(P.last.pack (P.emptyLeft B) ⟨_,f.base⟩).property,f.shadow B⟩

include B in
theorem front_top_mono (h : pair p q ∈ C.graph.orderCode) : FrontTop M b p q := by
  obtain ⟨u,w⟩ := pair_mem_prod.mp (C.graph.order_sub h)
  obtain ⟨_,_,_,_,rfl,f⟩ := graph_view C u
  obtain ⟨_,_,_,_,rfl,g⟩ := graph_view C w
  let x := P.emptyLeft B
  let a := P.last.pack x ⟨_,f.base⟩
  let b := P.last.pack x ⟨_,g.base⟩
  exact ⟨_,P.full.down P.full.carrier_mem a.property,_,P.full.down P.full.carrier_mem b.property,
    f.shadow B,g.shadow B,top_mono B a b ((P.last.order _ _ _ _).mpr
      ⟨P.add.refl _,(graph_le C h).1⟩)⟩


include B in
theorem shadow_below (h : pair p q ∈ P.locked.orderCode) :
    TopBelow M b (pair ∅ p) (pair ∅ q) := by
  obtain ⟨l,k⟩ := pair_mem_prod.mp (P.locked.order_sub h)
  let x := P.emptyLeft B
  exact top_mono B (P.last.pack x ⟨_,l⟩) (P.last.pack x ⟨_,k⟩)
    ((P.last.order _ _ _ _).mpr ⟨P.add.refl _,h⟩)

theorem change_left {x y z} (t : TopBelow M b (pair x p) y) (m : z ∈ M) :
    TopBelow M b (pair z p) y := by
  obtain ⟨_,a,_,c,⟨_,_,_,s,_,u,e,w⟩,k,l⟩ := t
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨_,a,_,c,⟨_,m,_,s,_,u,rfl,w⟩,k,l⟩

include B v in
theorem normalize_graph (s : LowerSigns P.locked c b O H) (x : C.graph.Conditions) :
    ∃ y : C.graph.Conditions, C.graph.le y x ∧ RegularGraph M y.val := by
  obtain ⟨q,d,e,r,i,h⟩ := graph_view C x.property
  let j : P.locked.Conditions := ⟨_,h.base⟩
  let t := P.emptyLeft B
  obtain ⟨y,m,l⟩ := normal_dense B v (P.last.pack t j)
  obtain ⟨u,p,rfl⟩ := P.last.unpack y
  have k := ((P.last.order u t p j).mp m).2
  have g := h.lower B s (p := p.val) k
  refine ⟨⟨_,g.valid⟩,?_,_,P.full.down P.full.carrier_mem (P.last.pack t p).property,g.shadow B,?_⟩
  · change pair (GData _ _ _ _) x.val ∈ C.graph.orderCode
    rw [i]
    exact gdata_order B g h k (.self _ _) (fun _ t => t)
  obtain ⟨A,am,R,rm,D,dm,S,sm,⟨_,_,_,qm,_,w,_,z,a,b,c,d⟩,f⟩ := l
  obtain ⟨_,rfl⟩ := pair_inj.mp a
  exact ⟨A,am,R,rm,D,dm,S,sm,⟨_,P.add.down P.add.carrier_mem t.property,
    _,qm,_,w,_,z,rfl,b,c,d⟩,f⟩

end IU1634.Internal
