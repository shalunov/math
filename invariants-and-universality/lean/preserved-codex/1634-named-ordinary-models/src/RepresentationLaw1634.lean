import WordSignals1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t L K F T E σ τ : ZFSet.{u}} {P : Plain M a b c}
    {G : Set P.full.Conditions}

def Respects (P : Plain M a b c) (F T L K : ZFSet.{u}) (p : P.full.Conditions) :=
  ∀ q : P.full.Conditions, P.full.le q p → ∀ i ∈ b, ∀ j ∈ a, ∀ x u v,
    pair i x ∈ F → Positive P.full L q i u → Positive P.full K q j v →
    (ThinHas M q.val x j → ∃ z s : P.full.Conditions, P.full.le z q ∧ P.full.le z s ∧
      pair (pair u v) s.val ∈ T) ∧
    (Blocked M q.val x j → ∀ s : P.full.Conditions, P.full.le q s → pair (pair u v) s.val ∉ T)

include B in
theorem response_law (v : Levels M l a b c t) (g : Generic P.full G)
    (e : HostPlan P G E F T) (l : Reading P.full b b σ L) (k : Reading P.full a b τ K)
    (h : Response P G F T L K) : ∃ p ∈ G, Respects P F T L K p := by
  have pm := P.full.carrier_mem
  let W := WordSignal P (ThinHas M)
  let Z := WordSignal P (Blocked M)
  let D := ZFSet.sep (ErrorAt M a b P.full.carrier P.full.orderCode F T L K W Z) P.full.carrier
  have dm : D ∈ M := errors_in B P v e.rows e.tests l.mem k.mem
  obtain ⟨p,u,d⟩ := ground_avoid B g dm (by
    intro p a w
    obtain ⟨_,i,_,j,_,x,_,r,rm,s,sm,ib,ja,y,⟨_,_,rfl,m⟩,⟨_,_,rfl,n⟩,t⟩ := mem_sep.mp w
    have xc := (pair_mem_prod.mp (e.indexed.1.1 y)).2
    have eq := h i ib j ja x r s y ⟨p,a,m⟩ ⟨p,a,n⟩
    rcases t with ⟨f,no⟩|⟨f,on'⟩
    · obtain ⟨q,u,b⟩ := eq.mp ⟨p,a,(signal_read B P v p xc ja).mp f⟩
      obtain ⟨z,_,l,r⟩ := g.directed a u
      exact no ⟨_,B.transitive pm z.property,z.property,l,_,B.transitive pm q.property,
        q.property,⟨_,B.space.pairing rm sm,rfl,b⟩,r⟩
    obtain ⟨_,_,qC,⟨_,_,rfl,b⟩,le⟩ := on'
    obtain ⟨q,t,qv⟩ := eq.mpr ⟨⟨_,qC⟩,g.upward a le,b⟩
    obtain ⟨z,_,u,w⟩ := g.directed a t
    obtain ⟨_,_,act⟩ := (signal_read B P v p xc ja).mp f
    have jb := v.second.2.1.2.1.1.1 _ v.second.2.1.1 _ ja
    exact (activates_lock p z u jb act).2 (thin_mono B q z w qv))
  refine ⟨p,u,?_⟩
  intro q le i ib j ja x r s y m n
  have xc := (pair_mem_prod.mp (e.indexed.1.1 y)).2
  have im := B.transitive v.second.1 ib
  have jm := B.transitive v.first.1 ja
  have xm := B.transitive v.third.1 xc
  have rm := B.transitive v.second.1 ((l.lookup _ _ _).mp m).2.1
  have sm := B.transitive v.second.1 ((k.lookup _ _ _).mp n).2.1
  have no : ¬ ((Reports M W q.val x j ∧ ¬ HostNear M P.full.carrier P.full.orderCode T q.val r s) ∨
       (Reports M Z q.val x j ∧ HostOn M P.full.carrier P.full.orderCode T q.val r s)) :=
    fun t => d q le (mem_sep.mpr ⟨q.property,i,im,j,jm,x,xm,r,rm,s,sm,ib,ja,y,
      ⟨_,B.space.pairing im rm,rfl,m⟩,⟨_,B.space.pairing jm sm,rfl,n⟩,t⟩)
  constructor
  · intro f
    have near : HostNear M P.full.carrier P.full.orderCode T q.val r s :=
      Classical.byContradiction fun a => no (.inl ⟨(signal_read B P v q xc ja).mpr f,a⟩)
    obtain ⟨z,_,zc,l,w,_,wc,⟨_,_,rfl,a⟩,b⟩ := near
    exact ⟨⟨z,zc⟩,⟨w,wc⟩,l,b,a⟩
  intro f t a b
  exact no (.inr ⟨(signal_read B P v q xc ja).mpr f,_,B.transitive pm t.property,t.property,
    ⟨_,B.space.pairing rm sm,rfl,b⟩,a⟩)

end IU1634.Internal
