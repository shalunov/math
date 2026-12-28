import UnseenWord1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t F L K σ τ T E W : ZFSet.{u}}
    {P : Plain M a b c} {G : Set P.full.Conditions}

include B in
theorem no_response (v : Levels M l a b c t) (g : Generic P.full G)
    (e : HostPlan P G E F T) (l : Reading P.full b b σ L) (k : Reading P.full a b τ K)
    (lf : IsFunc b b (val P.full G σ)) (kf : IsFunc a b (val P.full G τ)) :
    ¬ Response P G F T L K := by
  intro h
  obtain ⟨p,i,r⟩ := response_law B v g e l k h
  obtain ⟨x,j,u⟩ := l.total B g lf
  obtain ⟨y,m,w⟩ := k.total B g kf
  obtain ⟨z,t,zp,zx⟩ := g.directed i j
  obtain ⟨q,_,qz,qy⟩ := g.directed t m
  have tr {x y z : P.full.Conditions} (u : P.full.le x y) (w : P.full.le y z) : P.full.le x z :=
    P.full.trans (p := x) (q := y) (r := z) u w
  exact omit_word B v e l k q (fun s b => r s (tr b (tr qz zp)))
    (fun s b => u s (tr b (tr qz zx))) (fun s b => w s (tr b qy))

include B in
theorem word_omitted (v : Levels M l a b c t) (g : Generic P.full G) (e : HostPlan P G E F T)
    (r : ∀ i ∈ c, ∀ x ∈ a, pair i x ∈ W ↔ ∃ p ∈ G, ThinHas M p.val i x) :
    ¬ BinaryRep (extension P.full G) b a E (WordGuest b a c F W) := by
  rintro ⟨f,m,h,n,lf,kf,rep⟩
  obtain ⟨σ,sm,sn,rfl⟩ := (mem_extension _ _ _).mp m
  obtain ⟨τ,tm,tn,rfl⟩ := (mem_extension _ _ _).mp n
  obtain ⟨L,l⟩ := matrix_exists B P.full v.second.1 v.second.1 sm
  obtain ⟨K,k⟩ := matrix_exists B P.full v.first.1 v.second.1 tm
  have l' : Reading P.full b b σ L := ⟨l,sm,sn,v.second.1,v.second.1⟩
  have k' : Reading P.full a b τ K := ⟨k,tm,tn,v.first.1,v.second.1⟩
  apply no_response B v g e l' k' lf kf
  rintro i ib j ja x u w z ⟨p,d,s⟩ ⟨q,h,t⟩
  have ub := ((l.lookup _ _ _).mp s).2.1
  have wb := ((k.lookup _ _ _).mp t).2.1
  have xc := (pair_mem_prod.mp (e.indexed.1.1 z)).2
  have eq := rep i ib j ja u w ((l'.read B g ib ub).mpr ⟨p,d,s⟩)
    ((k'.read B g ja wb).mpr ⟨q,h,t⟩)
  rw [← e.read u ub w wb,← eq,← r x xc j ja]
  refine ⟨fun t => rel_mem.mpr ⟨ib,ja,x,xc,z,t⟩,?_⟩
  intro h
  obtain ⟨_,_,_,_,z',t⟩ := rel_mem.mp h
  exact func_single e.indexed.1 z' z ▸ t

include B in
theorem plain_negative (v : Levels M l a b c t) (P : Plain M a b c)
    {G : Set P.full.Conditions} (g : Generic P.full G) :
    NoBinaryHost (extension P.full G) b a := by
  have inc := stock_in_extension P.full g B.axioms.basic
  obtain ⟨W,m,r⟩ := words_exist B v g
  intro E e
  obtain ⟨F,T,h⟩ := host_plan B v g e
  refine ⟨_,guest_mem (generic_space B.axioms g) (inc v.first.1) (inc v.second.1)
    (inc v.third.1) (inc h.rows) m,?_,word_omitted B v g h r⟩
  intro z t
  unfold WordGuest relation at t
  exact (mem_sep.mp t).1

end IU1634.Internal
