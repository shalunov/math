import CohenRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {a c : ZFSet.{u}} {G : Set P.Conditions}

include B in
theorem ClosedIn.first (d : ClosedIn P) (g : Generic P G) (s : StepBound M omega a)
    (v : Square M c) (u : AtMost M c P.carrier) : NoCollapse P G a := by
  intro i j σ sm sn f
  have im := B.transitive s.mem j
  obtain ⟨H,m⟩ := matrix_exists B P s.mem im sm
  have k := B.short s.next B.nat s.mem j
  obtain ⟨X,x,b,T,t,un,hit⟩ := active_range B g ⟨m,sm,sn,s.mem,im⟩ f v
    ⟨im,B.compose im v.mem k (v.omega_le B)⟩ u
  have pc := P.carrier_mem
  have o := P.order_mem
  let L := relation P.carrier X (fun q z => ∃ i ∈ M, ∃ p ∈ M, z = pair i p ∧ pair q p ∈ P.orderCode)
  let W := relation i X (fun j z => ∃ p ∈ M, z = pair j p)
  have lm : L ∈ M := B.rel pc x.1 (by internal_def)
  have wm : W ∈ M := B.rel im x.1 (by internal_def)
  have a' : LocalVis P X i W L := by
    refine ⟨x,⟨im,k⟩,wm,lm,?_,?_,?_⟩
    · intro z r
      obtain ⟨j,l,p,h,rfl⟩ := mem_prod.mp (b.1 r)
      exact ⟨_,l,rel_mem.mpr ⟨l,r,p,B.transitive pc h,rfl⟩⟩
    · intro p q l z r h
      obtain ⟨_,_,_,m,_,n,e,h⟩ := rel_mem.mp h
      exact rel_mem.mpr ⟨q.property,r,_,m,_,n,e,order_mid P l h⟩
    intro t _
    refine ⟨1,?_⟩
    intro p S fin r
    apply (Set.ncard_le_one fin).mpr
    intro y u z v
    obtain ⟨_,_,q,_,rfl⟩ := rel_mem.mp (r _ u).2.1
    obtain ⟨_,_,w,_,rfl⟩ := rel_mem.mp (r _ v).2.1
    obtain ⟨_,_,_,_,_,_,e,l⟩ := rel_mem.mp (r _ u).2.2
    obtain ⟨_,_,_,_,_,_,e',l'⟩ := rel_mem.mp (r _ v).2.2
    exact pair_inj.mpr ⟨rfl,b.2 t q w (r _ u).1 (r _ v).1 _ p.property
      ((pair_inj.mp e).2.symm ▸ l) ((pair_inj.mp e').2.symm ▸ l')⟩
  obtain ⟨_,_,Y,y,_,_,cap⟩ := a'.capture B d g
  apply s.next.2.1.2 _ s.next.1
  exact least_index B.space s.mem y.1 B.nat B.natInfinite.1.1 y.2 t (by
    intro z m
    obtain ⟨j,l,p,a,w,e⟩ := hit z m
    exact ⟨_,cap p a _ w (rel_mem.mpr ⟨p.property,w,_,B.transitive im l,_,
      P.down pc p.property,rfl,P.refl _⟩),e⟩) un

end IU1634.Internal
