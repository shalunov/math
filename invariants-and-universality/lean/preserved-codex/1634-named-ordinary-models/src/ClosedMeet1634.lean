import ComparisonSizes1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {I R : ZFSet.{u}}

structure ClosedIn (P : InternalForcing M) : Prop where
  rank : Ranked M P.carrier
  fusion : OmegaFusion P

include B in
theorem ClosedIn.meet (d : ClosedIn P)
    (hi : I ∈ M) (k : Below M I omega) (hr : R ∈ M)
    {G : Set P.Conditions} (g : Generic P G) (p : P.Conditions) (hp : p ∈ G)
    (dense : ∀ i ∈ I, ∀ x : P.Conditions, P.le x p →
      ∃ y : P.Conditions, P.le y x ∧ pair i y.val ∈ R)
    (mono : ∀ i ∈ I, ∀ x y : P.Conditions, P.le y x → pair i x.val ∈ R → pair i y.val ∈ R) :
    ∃ q ∈ G, P.le q p ∧ ∀ i ∈ I, pair i q.val ∈ R := by
  obtain ⟨D,hm,f⟩ := k
  have pm := P.down P.carrier_mem p.property
  have o := P.order_mem
  let C := prod omega P.carrier
  have cm := B.space.prod B.nat P.carrier_mem
  have r : relation C P.carrier (Schedule M P.orderCode p.val D I R) ∈ M :=
    B.rel cm P.carrier_mem (by unfold Schedule; internal_def)
  obtain ⟨F,m,u,w⟩ := Ranked.pick B d.rank cm r (by
    intro z t
    obtain ⟨n,j,x,i,rfl⟩ := mem_prod.mp t
    let q : P.Conditions := ⟨x,i⟩
    have a := B.transitive B.nat j
    have b := P.down P.carrier_mem i
    by_cases l : P.le q p ∧ ∃ i ∈ I, pair i n ∈ D
    · obtain ⟨l,s,e,v⟩ := l
      obtain ⟨y,c,k⟩ := dense s e q l
      exact ⟨_,y.property,rel_mem.mpr ⟨t,y.property,n,a,x,b,rfl,c,
        fun _ _ _ _ h => f.2 _ _ _ v h ▸ k⟩⟩
    exact ⟨x,i,rel_mem.mpr ⟨t,i,n,a,x,b,rfl,P.refl q,
      fun e s _ j l' => (l ⟨e,s,j,l'⟩).elim⟩⟩)
  let A := ZFSet.sep (fun z => ∀ i ∈ M, i ∈ I → pair i z ∈ R) P.carrier
  have am : A ∈ M := B.sep P.carrier_mem (by internal_def)
  obtain ⟨q,mq,le,z⟩ := ground_meet_below B g am p hp (by
    intro x l
    obtain ⟨Z,zm,fn,eq,b⟩ := B.iterate P.carrier_mem m x.property u
    have step {n y z} (hn : n ∈ omega) (i : pair n y ∈ Z) (j : pair (insert n n) z ∈ Z) :
        pair z y ∈ P.orderCode ∧ (pair y p.val ∈ P.orderCode →
          ∀ t ∈ M, t ∈ I → pair t n ∈ D → pair t z ∈ R) := by
      obtain ⟨_,_,_,_,_,_,t,r⟩ := rel_mem.mp (w (b n hn y z i j))
      obtain ⟨rfl,rfl⟩ := pair_inj.mp t
      exact r
    have s : Descent P Z := ⟨fn,fun _ u _ _ i j => (step u i j).1⟩
    have e : s.term 0 = x := Subtype.ext (func_single fn (s.at_term 0) eq)
    obtain ⟨y,h⟩ := d.fusion Z zm s
    refine ⟨y,e ▸ h 0,mem_sep.mpr ⟨y.property,?_⟩⟩
    intro i im a
    obtain ⟨n,g,_⟩ := f.1.2 _ a
    obtain ⟨r,rfl⟩ := numbered (pair_mem_prod.mp (f.1.1 g)).2
    have xl : P.le (s.term r) p := P.trans (p := s.term r) (q := x) (r := p)
      (e ▸ s.le (Nat.zero_le r)) l
    exact mono i a _ _ (h (r+1))
      ((step (number_mem r) (s.at_term r) (s.at_term (r+1))).2 xl i im a g))
  exact ⟨q,mq,le,fun i j => (mem_sep.mp z).2 i (B.transitive hi j) j⟩

include B in
theorem plain_closed {a b c t} (v : Levels M l a b c t) (D : Plain M a b c) :
    ClosedIn D.locked :=
  ⟨((v.steps B).2.2.square B).rank D.locked.carrier_mem (locked_size B v D.q).2,
    locked_fusion B v D.q⟩

end IU1634.Internal
