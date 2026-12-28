import ActiveRange1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {K L c V f r : ZFSet.{u}}
    {G : Set R.Conditions}

include B in
theorem lift_preserved (h : Above P R) (g : Generic R G) (bounds : RowBound P R (restrictFilter P G))
    (s : StepBound M K L) (v : Square M c) (u : AtMost M c K) (w : AtMost M c R.carrier)
    (n : NoCollapse P (restrictFilter P G) L) : NoCollapse R G L := by
  intro i j σ sm sn f
  have a := s.base
  have inc := stock_in_extension R g B.axioms.basic
  have im := B.transitive s.mem j
  obtain ⟨e,em,e'⟩ := B.short s.next a.mem s.mem j
  have below := least_index (generic_space B.axioms g) (inc s.mem) (inc im) (inc a.mem)
    a.inf.1.1 ⟨_,inc em,e'⟩ ((mem_extension R G _).mpr ⟨σ,sm,sn,rfl⟩)
    (fun x l => by
      obtain ⟨y,t,_⟩ := f.1.2 x l
      exact ⟨_,(pair_mem_prod.mp (f.1.1 t)).2,t⟩) f.2
  obtain ⟨F,m,d⟩ := below
  obtain ⟨τ,tm,tn,rfl⟩ := (mem_extension R G F).mp m
  obtain ⟨H,z⟩ := matrix_exists B R s.mem a.mem tm
  obtain ⟨X,xm,b,T,t,un,hit⟩ := active_range B g ⟨z,tm,tn,s.mem,a.mem⟩ d v u w
  have k := h.generic B.space g
  have stock := stock_in_extension P k B.axioms.basic
  obtain ⟨A,am,l,t'⟩ := active_index B k bounds a b xm
  have low := least_index (generic_space B.axioms k) (stock s.mem) am (stock a.mem)
    a.inf.1.1 l (stock t) (by
      intro x j
      obtain ⟨i,y,p,o,q,r⟩ := hit x j
      obtain ⟨b,d,m,e⟩ := h.split p
      have g' : b ∈ restrictFilter P G := ⟨p,o,b,d,m,e,P.refl _⟩
      exact ⟨_,t' b g' _ q ⟨i,B.transitive a.mem y,_,R.down R.carrier_mem p.property,rfl,_,
        P.down P.carrier_mem b.property,_,m,e,P.refl _⟩,r⟩) un
  obtain ⟨y,ym,y'⟩ := low
  obtain ⟨β,bm,bn,rfl⟩ := (mem_extension P _ y).mp ym
  exact n _ s.next.1 _ bm bn y'

include B in
theorem IsPair.rows (p : IsPair P V f r R) (h : Above P R) (d : ClosedIn P)
    {J : Set P.Conditions} (j : Generic P J) : RowBound P R J := by
  intro I X u x t
  obtain ⟨_,_,Y,m,s,_,w⟩ := record_capture B p h t x u d j
  exact ⟨Y,m,s,w⟩

end IU1634.Internal
