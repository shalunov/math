import TailPreserve1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {V f r : ZFSet.{u}}
    {G : Set R.Conditions} (w : IsPair P V f r R) (h : Above P R)

def RecordOccurs (P : InternalForcing M) {R : InternalForcing M} (G : Set R.Conditions)
    (d : ZFSet.{u}) := ∃ x ∈ G, ∃ p : P.Conditions, x.val = pair p.val d

include B w in
theorem record_filter (vm : V ∈ M) (g : Generic R G) :
    ∃ D ∈ extension R G, ∀ d, d ∈ D ↔ RecordOccurs P G d := by
  have m := records_in B.space B.nat vm B.bits
  have a := P.carrier_mem
  let F := relation (records M V) R.carrier (fun d x => ∃ p ∈ M, p ∈ P.carrier ∧ x = pair p d)
  have fm : F ∈ M := B.rel m R.carrier_mem (by internal_def)
  obtain ⟨τ,t⟩ := read_set R B.axioms m fm
  refine ⟨_,reads_mem R t,fun d => ?_⟩
  rw [t.2.2 g]
  constructor
  · rintro ⟨_,x,s,k⟩
    obtain ⟨_,_,p,_,o,e⟩ := rel_mem.mp k
    exact ⟨x,s,⟨_,o⟩,e⟩
  rintro ⟨x,s,p,e⟩
  have z := x.property
  rw [e,w.carrier] at z
  have i := (rel_mem.mp z).2.1
  exact ⟨i,x,s,rel_mem.mpr ⟨i,x.property,_,B.transitive a p.property,p.property,e⟩⟩

include w h in
theorem record_reappears (g : Generic R G) {d}
    (x : R.Conditions) (q : P.Conditions) (e : x.val = pair q.val d)
    (j : q ∈ restrictFilter P G) (o : RecordOccurs P G d) : x ∈ G := by
  obtain ⟨r,i,p,b,m,u,l⟩ := j
  obtain ⟨s,k,t,y⟩ := o
  obtain ⟨z,a,v,n⟩ := g.directed i k
  obtain ⟨c,f,fm,eq⟩ := h.split z
  have le := P.trans (p := c) (q := p) (r := q) (h.mono z r c p f b eq u v) l
  obtain ⟨_,_,_,_,_,_,_,dm,gz,gs,_,rel⟩ := (w.order _ _).mp n
  have h₁ := (pair_inj.mp (gz.symm.trans eq)).2
  have h₂ := (pair_inj.mp (gs.symm.trans y)).2
  subst_vars
  exact g.upward a ((w.order z x).mpr ⟨_,P.down P.carrier_mem c.property,_,fm,_,
    P.down P.carrier_mem q.property,_,dm,eq,e,le,rel⟩)

end IU1634.Internal
