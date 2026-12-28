import BankBounds1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i J F X A D O H K Y I L U V σ : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B v s in
theorem horizontal_second (k : Horizontals C) {G : Set C.graph.Conditions}
    (g : Generic C.graph G) : NoCollapse C.graph G b := by
  intro I ib σ m n f
  have o := (v.steps B).2.1
  have im := B.transitive o.mem ib
  have small : AtMost M a I := ⟨im,B.short o.next o.base.mem o.mem ib⟩
  obtain ⟨T,t⟩ := matrix_exists B C.graph o.mem im m
  have h : Reading C.graph b I σ T := ⟨t,m,n,o.mem,im⟩
  obtain ⟨p,p',sep⟩ := h.separate B g f.2
  obtain ⟨q,q',tot⟩ := h.total B g f.1
  obtain ⟨z,_,l,u⟩ := g.directed p' q'
  obtain ⟨r,d,e,A,eq,y⟩ := graph_view C z.property
  have cm := C.graph.carrier_mem
  have po := C.graph.order_mem
  have zm := B.transitive cm z.property
  have tm := t.mem
  let L := relation I C.graph.carrier (fun i x => pair x z.val ∈ C.graph.orderCode ∧
    ∃ w ∈ M, Reports M T x w i)
  have lm : L ∈ M := B.rel im cm (by unfold Reports; internal_def)
  obtain ⟨j,a,Y,m',sub,cap⟩ := horizontal_capture B v k small ⟨_,y.base⟩ lm
  have down : LowerSigns P.locked c b O H := s.down B v
  have g' := y.lower B down (p := j.val) a
  let w : C.graph.Conditions := ⟨_,g'.valid⟩
  have wz : C.graph.le w z := by
    change pair (GData _ _ _ _) z.val ∈ C.graph.orderCode
    rw [eq]
    exact gdata_order B g' y a (.self _ _) (fun _ t => t)
  have below : UnderBase M P.locked.orderCode w.val j.val :=
    ⟨_,g'.base_mem,⟨_,B.space.pairing (B.space.pairing y.dom y.edges) y.entries.1,rfl⟩,P.locked.refl _⟩
  let W := relation (prod Y I) b (fun v x => ∃ t ∈ M, ∃ i ∈ M, v = pair t i ∧
    pair t z.val ∈ C.graph.orderCode ∧ Reports M T t x i)
  have b' := m'.times B small o.base
  have wm : W ∈ M := B.rel b'.1 o.mem (by unfold Reports; internal_def)
  apply o.next.2.1.2 _ o.next.1
  refine B.image_bound o.base b'.1 o.mem wm b'.2 ?_ ?_
  · intro v x y m n
    obtain ⟨_,_,_,_,_,_,rfl,a,_,_,rfl,b⟩ := rel_mem.mp m
    obtain ⟨_,_,_,_,_,_,eq,_,_,_,rfl,c⟩ := rel_mem.mp n
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact sep ⟨_,(pair_mem_prod.mp (C.graph.order_sub a)).1⟩ (order_mid C.graph a l) x y _ b c
  intro x xb
  obtain ⟨r,l',i,w'⟩ := tot w (order_mid C.graph wz u) _ xb
  obtain ⟨r',g,reg⟩ := normalize_graph B v down r
  have ix := ((h.lookup _ _ _).mp w').2.1
  have xm := B.transitive o.mem xb
  have it := B.transitive im ix
  have high := order_mid C.graph g l'
  have z' := order_mid C.graph high wz
  obtain ⟨b,bm,v',t,v1,v2⟩ := cap _ ix r' (below.extend B (C := C) high) reg
    (rel_mem.mpr ⟨ix,r'.property,z',_,xm,_,B.space.pairing xm it,rfl,h.down B g w'⟩)
  obtain ⟨_,_,a',x',_,_,_,rfl,rp⟩ := rel_mem.mp v'
  have ex := sep t (order_mid C.graph v1 (order_mid C.graph z' l)) x x' i
    (h.down B (order_mid C.graph v1 g) w') (h.down B v2 rp)
  subst x'
  have v := pair_mem_prod.mpr ⟨bm,ix⟩
  exact ⟨_,v,rel_mem.mpr ⟨v,xb,_,B.transitive cm b.property,_,it,rfl,a',_,
    B.space.pairing xm it,rfl,rp⟩⟩

end IU1634.Internal
