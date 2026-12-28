import ProjectedModels1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} {G : Set R.Conditions}
    (h : IsProduct P Q R) (g : Generic R G) {N : ZFSet.{u}}

/-- The literal same carrier and order, with the later ambient membership witnesses. -/
def inModel (Q : InternalForcing M) (U : Space N) (inc : M ⊆ N) : InternalForcing N where
  down := U.down
  carrier := Q.carrier
  orderCode := Q.orderCode
  carrier_mem := inc Q.carrier_mem
  order_mem := inc Q.order_mem
  order_sub := Q.order_sub
  refl := Q.refl
  trans := Q.trans

def secondOrder (B : Ground M l) {P : InternalForcing M} {J : Set P.Conditions}
    (j : Generic P J) (Q : InternalForcing M) : InternalForcing (extension P J) :=
  inModel Q (generic_space B.axioms j) (stock_in_extension P j B.axioms.basic)

include B h g in
theorem IsProduct.second_generic :
    let j := (h.project (B.axioms.basic.checkFragment R).toGroundBase g).1
    Generic (secondOrder B j Q) (h.right G) := by
  obtain ⟨j,k⟩ := h.project (B.axioms.basic.checkFragment R).toGroundBase g
  refine ⟨k.nonempty,k.directed,k.upward,?_⟩
  intro D dm _ dense
  obtain ⟨σ,sm,sn,rfl⟩ := (mem_extension P (h.left G) D).mp dm
  obtain ⟨T,t⟩ := entries_exist B P Q.carrier_mem sm sn
  let below := fun p q => ∃ p' ∈ M, ∃ q' ∈ M, p' ∈ P.carrier ∧ q' ∈ Q.carrier ∧
      pair p' p ∈ P.orderCode ∧ pair q' q ∈ Q.orderCode ∧ pair q' p' ∈ T
  let A := relation P.carrier Q.carrier (fun p q => pair q p ∈ T ∨ ¬ below p q)
  have pm := P.carrier_mem
  have qm := Q.carrier_mem
  have om := P.order_mem
  have fm := Q.order_mem
  have tm := t.mem
  have am : A ∈ M := B.rel pm qm (by unfold below; internal_def)
  have sub : A ⊆ R.carrier := by
    rw [h.carrier]
    exact fun _ a => (mem_sep.mp a).1
  obtain ⟨z,u,a⟩ := g.meets am sub (by
    intro r
    obtain ⟨p,q,rfl⟩ := h.unpack r
    by_cases e : below p.val q.val
    · obtain ⟨x,_,y,_,i,l,b,c,d⟩ := e
      exact ⟨h.pack ⟨x,i⟩ ⟨y,l⟩,(h.order _ p _ q).mpr ⟨b,c⟩,rel_mem.mpr ⟨i,l,.inl d⟩⟩
    exact ⟨_,R.refl _,rel_mem.mpr ⟨p.property,q.property,.inr e⟩⟩)
  obtain ⟨p,q,rfl⟩ := h.unpack z
  obtain ⟨pj,qk⟩ := (h.factors g p q).mp u
  refine ⟨q,qk,(t.hit j _ q.property).mpr ⟨p,pj,((rel_mem.mp a).2.2.resolve_right ?_)⟩⟩
  intro no
  obtain ⟨w,l,v⟩ := dense q
  obtain ⟨y,i,e⟩ := (t.hit j _ w.property).mp v
  obtain ⟨x,_,b,c⟩ := j.directed i pj
  exact no ⟨_,B.transitive pm x.property,_,B.transitive qm w.property,x.property,w.property,c,l,
    t.down b e⟩

end IU1634.Internal
