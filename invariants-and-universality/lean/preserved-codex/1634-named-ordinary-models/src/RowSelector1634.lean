import RecordCount1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {I H c : ZFSet.{u}}

include B in
theorem row_selector (v : Square M c) (u : AtMost M c I) (w : AtMost M c P.carrier)
    (hm : H ∈ M) (down : ∀ i ∈ I, ∀ p q : P.Conditions, P.le q p →
      pair i p.val ∈ H → pair i q.val ∈ H) :
    ∃ D, Ranked M D ∧ CompatibleRow P I D ∧ D ⊆ H ∧
    ∀ {G}, Generic P G → ∀ i ∈ I, (∃ p ∈ G, pair i p.val ∈ H) ↔ ∃ q ∈ G, pair i q.val ∈ D := by
  have im := u.1
  have pc := P.carrier_mem
  have po := P.order_mem
  let X := ZFSet.sep (fun z => z ∈ H) (prod I P.carrier)
  have xm : X ∈ M := B.sep (B.space.prod im pc) (by internal_def)
  have sub : X ⊆ prod I P.carrier := fun _ t => (mem_sep.mp t).1
  have size := (u.times B w v).subset B v.mem xm sub
  have rx := v.rank xm size.2
  let E := relation X X (Overlaps M P.carrier P.orderCode)
  have em : E ∈ M := B.rel xm xm (by unfold Overlaps CompatibleAt; internal_def)
  have rf (x) (a : x ∈ X) : pair x x ∈ E := by
    obtain ⟨i,j,p,k,rfl⟩ := mem_prod.mp (sub a)
    have m := B.transitive pc k
    have l := P.refl ⟨p,k⟩
    exact rel_mem.mpr ⟨a,a,_,B.transitive im j,_,m,_,m,rfl,rfl,_,m,k,l,l⟩
  have sy (x) (a : x ∈ X) (y) (b : y ∈ X) (k : pair x y ∈ E) : pair y x ∈ E := by
    obtain ⟨_,_,_,m,_,n,_,r,g,l,_,s,t,i,j⟩ := rel_mem.mp k
    exact rel_mem.mpr ⟨b,a,_,m,_,r,_,n,l,g,_,s,t,j,i⟩
  obtain ⟨k,km,n,p⟩ := B.gch _ v.mem v.inf
  have step : StepBound M c k := ⟨v,km,n,p⟩
  obtain ⟨D,dm,d,hit⟩ := maximal_ground B step rx em rf sy
    (fun _ m a => (size.subset B v.mem m a.1).2)
  have dh : D ⊆ H := fun _ t => (mem_sep.mp (d.1 t)).2
  refine ⟨D,Ranked.subset B rx dm d.1,⟨fun _ a => sub (d.1 a),?_⟩,dh,?_⟩
  · intro i x y a b z t g h
    obtain ⟨j,r⟩ := pair_mem_prod.mp (sub (d.1 a))
    have s := (pair_mem_prod.mp (sub (d.1 b))).2
    exact (pair_inj.mp (d.2 _ a _ b (rel_mem.mpr ⟨d.1 a,d.1 b,_,B.transitive im j,
      _,B.transitive pc r,_,B.transitive pc s,rfl,rfl,_,B.transitive pc t,t,g,h⟩))).2
  intro G g i j
  refine ⟨?_,fun ⟨q,a,b⟩ => ⟨q,a,dh b⟩⟩
  rintro ⟨p,l,y⟩
  have m := B.transitive im j
  let L := ZFSet.sep (fun r => ∃ q ∈ M, q ∈ P.carrier ∧ pair i q ∈ D ∧ pair r q ∈ P.orderCode)
    P.carrier
  have lm : L ∈ M := B.sep pc (by internal_def)
  obtain ⟨r,m,_,b⟩ := ground_meet_below B g lm p l (by
    intro p' l'
    obtain ⟨y,a,k⟩ := hit _ (mem_sep.mpr ⟨pair_mem_prod.mpr ⟨j,p'.property⟩,down i j p p' l' y⟩)
    obtain ⟨_,_,_,_,_,_,q,u,x,rfl,r,_,t,l,s⟩ := rel_mem.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp x
    exact ⟨⟨r,t⟩,l,mem_sep.mpr ⟨t,_,u,(pair_mem_prod.mp (sub (d.1 a))).2,a,s⟩⟩)
  obtain ⟨_,q,_,c,f,x⟩ := mem_sep.mp b
  exact ⟨⟨q,c⟩,g.upward m x,f⟩

end IU1634.Internal
