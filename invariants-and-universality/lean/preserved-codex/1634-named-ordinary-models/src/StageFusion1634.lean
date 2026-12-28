import GraphLimit1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {I a b c t O H : ZFSet.{u}} {P : Plain M a b c}
  (v : Levels M l a b c t) (C : Comparison P O H) (s : LowerSigns P.locked c b O H)

include B v C s in
theorem stage_fusion (u : DirectedIn C.graph I) (k : Below M I omega) :
    ∃ z : C.graph.Conditions, ∀ p ∈ I, pair z.val p ∈ C.graph.orderCode := by
  obtain ⟨p,l⟩ := graph_base_bound B v u k
  obtain ⟨D,m,E,n,g,t⟩ := graph_limit B v u k
  obtain ⟨b',c'⟩ := v.bc B
  have w := (v.steps B).2.2.base
  have x := atoms_size B w
  obtain ⟨S,r,h,e⟩ := join_field B u k .signs (Ranked.mul B c' (w.rank x.1 x.2)) (by
    intro q d e r m
    exact ⟨m.entries.2.1,m.entries.1,(v.steps B).1.reduce B m.entries.1 m.entries.2.2⟩)
  have j : Support M c b a S := ⟨r.1,h,_,v.first.2.1.1,r.2⟩
  have inc {q d e' r} (y : GData q d e' r ∈ I) : r ⊆ S :=
    fun _ m => (e _).mpr ⟨_,_,_,_,y,m⟩
  have stable {q d e' r'} (y : GData q d e' r' ∈ I) {i x}
      (im : i ∈ M) (xm : x ∈ M) (a : pair i x ∈ r') :
      pair (pair i x) (Front M i p.val D E S) ∈ O ∧
      ∀ y ∈ M, pair i y ∈ r' → pair (pair (pair i x) y) (Front M i p.val D E S) ∈ H := by
    have f := u.view y
    have v := (passes_iff B f.base_mem f.dom f.edges f.entries).mp f.law i im x xm a
    have h' : Trunc M i S ⊆ prod c (atoms b) := fun _ t => h ((trunc_cut M i S).1 t)
    have k (z) := s (i := i) (x := x) (y := z) m n (trunc_in B im r.1) g.1 g.edges_sub h'
      (l _ _ _ _ y) (t _ _ _ _ y) (trunc_mono M i (inc y))
    exact ⟨(k x).1 v.1,fun _ i y => (k _).2 (v.2 _ i y)⟩
  have pm := P.locked.down P.locked.carrier_mem p.property
  have valid : GView C p.val D E S := by
    refine ⟨p.property,m,n,g,j,(passes_iff B pm m n j).mpr ?_⟩
    intro i im x xm a
    obtain ⟨_,_,_,_,y,u'⟩ := (e _).mp a
    refine ⟨(stable y im xm u').1,?_⟩
    intro z zm b
    obtain ⟨_,_,_,_,w,v⟩ := (e _).mp b
    obtain ⟨_,_,_,_,d,⟨_,_,f⟩,⟨_,_,f'⟩⟩ := u.joint y w
    exact (stable d im xm (f u')).2 _ zm (f' v)
  refine ⟨⟨_,valid.valid⟩,?_⟩
  intro z i
  obtain ⟨_,_,_,_,rfl,f⟩ := graph_view C (u.sub i)
  exact gdata_order B valid f (l _ _ _ _ i) (t _ _ _ _ i) (inc i)

include B v C s in
theorem stage_closed : ClosedIn C.graph := by
  have a := stage_size B v C
  refine ⟨((v.steps B).2.2.square B).rank a.1 a.2,?_⟩
  intro Z m d
  obtain ⟨I,u,r,e⟩ := descent_range B m d
  obtain ⟨p,h⟩ := stage_fusion B v C s u r
  exact ⟨p,fun n => h _ (e n)⟩

include B v C s in
theorem comparison_first {G : Set C.full.Conditions} (g : Generic C.full G) :
    NoCollapse C.full G a ∧ PowerSize (extension C.full G) omega b :=
  ⟨(stage_closed B v C s).preserve B C.ending (v.steps B).1 P.reals g,
   comparison_continuum B v C g (stage_closed B v C s)⟩

end IU1634.Internal
