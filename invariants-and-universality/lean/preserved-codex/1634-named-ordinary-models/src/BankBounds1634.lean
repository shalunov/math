import CapturedSigns1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z q d e r p f g u J F X A D O H K Y I L U V σ : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B v in
theorem cut_above (ic : i ∈ c) (h : GView C q d e r) (m : p ∈ C.graph.carrier)
    (o : EarlierData M i p) (l : pair (GData q d e r) p ∈ C.graph.orderCode) :
    pair (Front M i q d e r) p ∈ C.graph.orderCode := by
  obtain ⟨_,_,_,_,rfl,w⟩ := graph_view C m
  obtain ⟨a,t,k⟩ := graph_le C l
  exact gdata_order B (h.front B v ic) w a t
    (before_sub B (w.before B o) w.entries.1 w.entries.2.1 k)

include B v s in
theorem bounded_decisions (k : Horizontals C) (m : SignedBank C.graph (prod b b) b σ U V)
    (ic : i ∈ c) (j : Listed M J i U V) (ab : BoundedBook M i U) (d : BoundedBook M i V) :
    BoundedDecisions C J i := by
  intro y yb q
  have o := (v.steps B).2.1
  have bm := o.mem
  have ym := B.transitive bm yb
  have im : AtMost M a y := ⟨ym,B.short o.next o.base.mem bm yb⟩
  have cm := C.graph.carrier_mem
  have po := C.graph.order_mem
  have um := m.yes.1
  have vm := m.no.1
  let L := relation y C.graph.carrier (fun x p => HitsAt C.graph U V (pair x y) p)
  have lm : L ∈ M := by
    have w := (((two um vm).cons po).cons ym).cons cm
    have args := (w.cons cm).cons ym
    apply relation_mem B.space ym cm w
    unfold HitsAt
    space_def B.space args
  obtain ⟨p,l,Y,n,r,t⟩ := horizontal_capture B v k im q lm
  obtain ⟨z,zb,z'⟩ := vertex_bound B v (C := C) n r
  refine ⟨p,l,z,zb,?_⟩
  intro x u' w b' g
  have edge := pair_mem_prod.mpr ⟨o.next.2.1.1.1 _ yb _ u',yb⟩
  obtain ⟨w',h,f⟩ := m.total _ edge w
  obtain ⟨w'',v',norm⟩ := normalize_graph B v (s.down B v) w'
  obtain ⟨j',y',a',t',l',h'⟩ := t _ u' w'' (g.extend B (C := C) (order_mid C.graph v' h))
    norm (rel_mem.mpr ⟨u',w''.property,f.lower v'⟩)
  obtain ⟨_,_,_,_,eq,vw⟩ := graph_view C t'.property
  have low := order_mid C.graph l' (order_mid C.graph v' h)
  rw [eq] at low
  refine ⟨⟨_,(vw.front B v ic).valid⟩,cut_above B v ic vw w.property b' low,
    (Before.cut M i _).earlier,?_⟩
  obtain ⟨p',t'',s',z''⟩ := (rel_mem.mp a').2.2
  obtain ⟨_,_,_,_,ep,_⟩ := graph_view C t''
  obtain ⟨_,_,_,_,ej,_⟩ := graph_view C j'.property
  have l := order_mid C.graph h' s'
  rw [eq,ep] at l
  rw [ej,ep] at s'
  rw [ep] at z''
  rw [ej] at y'
  exact prior_witness B v s j m ic ab d vw l z''
    (fun _ u => z' _ _ _ _ y' ((graph_le C s').2.1.1 u))

include B v s in
theorem universal_from_horizontal (k : Horizontals C) (h : Chain C.graph b)
    {G : Set C.graph.Conditions} (g : Generic C.graph G) :
    GraphUniversal (extension C.graph G) b (val C.graph G C.host) :=
  signed_universal B v s h (fun m ic l u t => bounded_decisions B v s k m ic l u t) g

end IU1634.Internal
