import ActiveIndex1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {K L H σ c : ZFSet.{u}}
    {G : Set R.Conditions}

include B in
theorem active_range (g : Generic R G) (h : Reading R L K σ H)
    (f : Injects L K (val R G σ)) (v : Square M c) (u : AtMost M c K)
    (r : AtMost M c R.carrier) :
    ∃ X, Ranked M X ∧ CompatibleRow R K X ∧ ∃ T ∈ M,
      (∀ x y z, pair x z ∈ T → pair y z ∈ T → x = y) ∧
      ∀ x ∈ L, ∃ i ∈ K, ∃ p ∈ G, pair i p.val ∈ X ∧ pair x (pair i p.val) ∈ T := by
  obtain ⟨s,gs,sep⟩ := h.separate B g f.2
  have hm := h.mem
  have pc := R.carrier_mem
  have po := R.order_mem
  have sm := R.down pc s.property
  let W := relation K R.carrier (fun i p => pair p s.val ∈ R.orderCode ∧ ∃ x ∈ M, Reports M H p x i)
  have wm : W ∈ M := B.rel h.right pc (by unfold Reports; internal_def)
  obtain ⟨X,xm,a,sub,hit⟩ := row_selector B (P := R) v u r wm (by
    intro i l p q j m
    obtain ⟨_,_,b,x,t,_,z,rfl,o⟩ := rel_mem.mp m
    exact rel_mem.mpr ⟨l,q.property,R.trans (p := q) (q := p) (r := s) j b,
      x,t,_,z,rfl,h.down B (q := q) (p := p) j o⟩)
  let T := relation L X (fun x z => ∃ i ∈ M, ∃ p ∈ M, z = pair i p ∧ Reports M H p x i)
  have tm : T ∈ M := B.rel h.left xm.1 (by unfold Reports; internal_def)
  refine ⟨X,xm,a,T,tm,?_,?_⟩
  · intro x y z b d
    obtain ⟨_,m,i,_,p,_,rfl,_,_,rfl,o⟩ := rel_mem.mp b
    obtain ⟨_,_,_,_,_,_,e,_,_,rfl,o'⟩ := rel_mem.mp d
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨_,k,l,_⟩ := rel_mem.mp (sub m)
    exact sep ⟨_,k⟩ l x y i o o'
  intro x l
  obtain ⟨i,b,_⟩ := f.1.2 x l
  have j := (pair_mem_prod.mp (f.1.1 b)).2
  obtain ⟨p,m,t⟩ := (h.read B g l j).mp b
  obtain ⟨q,d,z,k⟩ := g.directed m gs
  have e := B.transitive h.left l
  have v := B.transitive h.right j
  have y := B.space.pairing e v
  obtain ⟨r,gr,o⟩ := (hit g i j).mp ⟨q,d,rel_mem.mpr ⟨j,q.property,k,x,e,_,y,rfl,
    h.down B (p := p) (q := q) z t⟩⟩
  obtain ⟨_,_,rs,w,_,_,_,rfl,b⟩ := rel_mem.mp (sub o)
  obtain ⟨z,_,zp,zr⟩ := g.directed m gr
  have eq := sep z (R.trans (p := z) (q := r) (r := s) zr rs) w x i
    (h.down B (p := r) (q := z) zr b) (h.down B (p := p) (q := z) zp t)
  subst w
  exact ⟨i,j,r,gr,o,rel_mem.mpr ⟨l,o,_,v,_,R.down pc r.property,rfl,_,y,rfl,b⟩⟩

end IU1634.Internal
