import ChainSchedule1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t p A R D S q C U E T : ZFSet.{u}} {P : Plain M a b c}

theorem Form.extract (h : Form P p A R D S) (k : Form P q C U E T)
    (l : P.full.le ⟨_,h.mem⟩ ⟨_,k.mem⟩) :
    P.add.le ⟨_,h.add⟩ ⟨_,k.add⟩ ∧ Locks b A R C U ∧ Locks b D S E T := by
  have y := (pair_mem_prod.mp (P.last.carrier ▸ h.mem :
    pair p (pair (pair A R) (pair D S)) ∈ prod P.add.carrier P.locked.carrier)).2
  have z := (pair_mem_prod.mp (P.last.carrier ▸ k.mem :
    pair q (pair (pair C U) (pair E T)) ∈ prod P.add.carrier P.locked.carrier)).2
  obtain ⟨m,n⟩ := (P.last.order ⟨_,h.add⟩ ⟨_,k.add⟩ ⟨_,y⟩ ⟨_,z⟩).mp l
  obtain ⟨_,_,_,_,_,_,_,_,e,f,s,t⟩ := (P.q.order _ _).mp n
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp f
  exact ⟨m,row_pair s,row_pair t⟩

include B in
theorem top_mono (x y : P.full.Conditions) (l : P.full.le x y) :
    TopBelow M b x.val y.val := by
  obtain ⟨p,A,R,D,S,ex,h⟩ := to_form P x.property
  obtain ⟨q,C,U,E,T,ey,k⟩ := to_form P y.property
  obtain rfl : x = ⟨_,h.mem⟩ := Subtype.ext ex
  obtain rfl : y = ⟨_,k.mem⟩ := Subtype.ext ey
  exact h.below B k (h.extract k l).2.1

include B in
theorem normal_dense (v : Levels M l a b c t) (x : P.full.Conditions) :
    ∃ y : P.full.Conditions, P.full.le y x ∧ Normal M y.val := by
  obtain ⟨p,A,R,D,S,ex,h⟩ := to_form P x.property
  obtain rfl : x = ⟨_,h.mem⟩ := Subtype.ext ex
  have k := v.steps B
  have m := h.first
  have d := h.second
  have L : Tier M c b b (A ∪ D) R := by
    refine ⟨fun _ u => (mem_union.mp u).elim (fun i => m.1 i) (fun i => d.1 i),
      ⟨_,k.2.1.next.1,k.2.1.base.sum B h.outer h.inner (k.2.1.reduce B h.outer m.2.1)
        (B.compose h.inner v.first.1 (k.1.reduce B h.inner d.2.1) (k.1.smaller B).2)⟩,?_,?_⟩
    · intro z u
      obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp (m.2.2.1 u)
      exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl i),j⟩
    intro i _
    by_cases l : i ∈ A
    · exact m.2.2.2 i l
    have z := B.transitive B.nat omega_zero
    exact ⟨∅,z,null_sub _,⟨_,k.2.1.next.1,B.below_sub z v.first.1 (null_sub _)⟩,
      fun _ _ => ⟨fun u => (notMem_empty _ u).elim,fun u => (l (pair_mem_prod.mp (m.2.2.1 u)).1).elim⟩⟩
  have q : Form P p (A ∪ D) R D S :=
    ⟨h.add,B.space.union h.outer h.inner,h.top,h.inner,h.thin,L,d,h.agrees⟩
  exact ⟨⟨_,q.mem⟩,q.le B h (P.add.refl _) ⟨fun _ t => mem_union.mpr (.inl t),
    fun _ t => t,fun _ _ _ _ _ _ _ => Iff.rfl⟩ (locks_id _ _ _),
    (q.normal B).mpr (fun _ u => mem_union.mpr (.inr u))⟩

theorem TopBelow.trans {x y z} (h : TopBelow M b x y) (k : TopBelow M b y z) :
    TopBelow M b x z := by
  obtain ⟨_,u,_,_,i,j,l⟩ := h
  obtain ⟨_,_,_,w,q,r,t⟩ := k
  obtain rfl := top_unique j q
  exact ⟨_,u,_,w,i,r,row_trans l t⟩

end IU1634.Internal
