import SINWeightedWord16410
import SINCubeBasis16410

/-! The one-edge cutoff bound for the actual dyadic word gauge. No
contraction or triangle inequality is inferred from this upper bound. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private theorem one_member (i : M.obj) : M.mem i M.one ↔ i = M.empty := by
  refine (M.mem_succ _ _).trans ⟨?_,Or.inr⟩
  exact fun h => h.elim (fun bad => (M.laws.empty_spec _ bad).elim) id

private theorem unit_graph {A a : M.obj} (ha : M.mem a A) :
    ∃ l, M.Map l M.one A ∧ M.atPair l M.empty a := by
  obtain ⟨l,hl⟩ := M.relate M.one A (M.env a) (fun s => s 1 = s 2) (by sets16410)
  obtain ⟨fm,read⟩ := Rel.map hl (fun _ _ => ⟨a,ha,rfl,fun _ _ e => e⟩)
  exact ⟨l,fm,(hl.2 _ _ ((one_member _).mpr rfl) ha).mpr rfl⟩

theorem singleton_product_cardinal {a p : M.obj} (hP : M.Product M.one a p) :
    M.Equinum p a := by
  have row (z : M.obj) : M.mem z p ↔ ∃ x, M.mem x a ∧ z = M.ordered M.empty x := by
    constructor
    · intro h
      obtain ⟨x,y,hx,hy,e⟩ := (hP z).mp h
      exact ⟨y,hy,((one_member x).mp hx) ▸ e⟩
    · rintro ⟨x,hx,rfl⟩
      exact (hP _).mpr ⟨_,x,(one_member _).mpr rfl,hx,rfl⟩
  obtain ⟨s,hs⟩ := M.relate p a (M.env M.empty)
    (fun z => z 0 = M.ordered (z 2) (z 1)) (by sets16410)
  obtain ⟨t,ht⟩ := M.relate a p (M.env M.empty)
    (fun z => z 1 = M.ordered (z 2) (z 0)) (by sets16410)
  exact antisymm (disjoint_codes hs (fun z hz => (row z).mp hz)
    (fun _ _ _ _ _ _ p q => p.trans q.symm))
    (disjoint_codes ht (fun x hx => ⟨_,(row _).mpr ⟨x,hx,rfl⟩,rfl⟩)
      (fun _ _ _ _ _ _ p q => (ordered_inj (p.symm.trans q)).2))

/-- A literal one-edge witness with allocated numerator 1, denominator
the selected internal dyadic denominator, and product that edge. -/
theorem weighted_single_edge (G : GroupCode M) {t basis powers : M.obj}
    (B : NormalCubeBasis G t basis) (D : DyadicDenominators M powers)
    {n a : M.obj} (hn : M.mem n M.omega) (ha : M.mem a G.carrier)
    (edge : M.mem a (M.app basis n)) :
    WeightedWord M M.empty M.omega G.carrier G.mul G.id basis powers
      a M.one (M.app powers n) := by
  have zω := M.laws.infinity.1.1
  have oω : M.mem M.one M.omega := M.laws.infinity.1.2 _ zω
  have zeroOne := (one_member (M := M) M.empty).mpr rfl
  obtain ⟨l,lm,l0⟩ := unit_graph ha
  obtain ⟨lev,vm,v0⟩ := unit_graph hn
  obtain ⟨p,hp⟩ := word_scan_exists G oω lm
  have atOne : M.mem M.one (M.succ M.one) := (M.mem_succ _ _).mpr (.inr rfl)
  have prod : M.app p M.one = a := by
    have act : G.prod G.id a = a := (G.unit_law a ha).1
    change M.app p (M.succ M.empty) = a
    rw [hp.step _ zeroOne,hp.start,map_at lm l0]
    exact act
  have value : WordValue G l M.one a := ⟨p,hp,prod ▸ (hp.map.2 _ atOne).2⟩
  let alloc := M.singleton (M.ordered M.empty M.empty)
  have ar (i j) : M.atPair alloc i j ↔ i = M.empty ∧ j = M.empty := by
    unfold Sets.atPair alloc Sets.singleton
    rw [M.laws.pair_spec]
    exact ⟨fun h => ordered_inj (h.elim id id),fun ⟨e,f⟩ => .inl (by rw [e,f])⟩
  refine ⟨M.one,l,lev,alloc,oω,lm,vm,(raw_word_value G oω lm).mpr value,?_ ,?_⟩
  · intro i x k U hi lx lk kU
    have i₀ := (one_member i).mp hi
    subst i
    have xe : x = a := (map_at lm lx).symm.trans (map_at lm l0)
    have ke : k = n := (map_at vm lk).symm.trans (map_at vm v0)
    subst x k
    exact (map_at B.map kU) ▸ edge
  · refine ⟨fun i j h =>
      ⟨(one_member i).mpr ((ar i j).mp h).1,(one_member j).mpr ((ar i j).mp h).2⟩,?_ ,?_⟩
    · intro j hj
      have j₀ := (one_member j).mp hj
      exact ⟨M.empty,zeroOne,(ar _ _).mpr ⟨rfl,j₀⟩,fun i hi _ => (one_member i).mp hi⟩
    · intro i k d hi ik kd
      have i₀ := (one_member i).mp hi
      subst i
      have kn : k = n := (map_at vm ik).symm.trans (map_at vm v0)
      subst k
      have hd : M.app powers n = d := map_at D.map kd
      obtain ⟨P,hP⟩ := M.cartesian M.one d
      exact ⟨M.one,P,fun j => ⟨fun hj => ⟨hj,(ar _ _).mpr ⟨rfl,(one_member j).mp hj⟩⟩,
        And.left⟩,hP,hd.symm ▸ singleton_product_cardinal hP⟩

theorem cost_lt_of_radius_lt (r q : Radius M) (h : r.le q) (no : ¬q.le r) :
    CostLT M r.num r.den q.num q.den := by
  obtain ⟨P,Q,hP,hQ,l⟩ := h
  exact ⟨P,Q,hP,hQ,l,fun n => no ⟨Q,P,hQ,hP,n⟩⟩

/-- Every basic edge enters all strictly larger internal rational
distance cuts, with an actual one-edge allocation witness. -/
theorem word_cut_of_single_edge (G : GroupCode M) {t basis powers : M.obj}
    (B : NormalCubeBasis G t basis) (D : DyadicDenominators M powers)
    {n a : M.obj} (hn : M.mem n M.omega) (ha : M.mem a G.carrier) (q : Radius M)
    (edge : M.mem a (M.app basis n)) (lt : (dyadicRadius D n hn).le q)
    (notLe : ¬q.le (dyadicRadius D n hn)) :
    WordCut M M.empty M.omega G.carrier G.mul G.id basis powers a q.num q.den :=
  ⟨M.one,M.app powers n,M.laws.infinity.1.2 _ M.laws.infinity.1.1,
    (D.map.2 _ hn).1,dyadic_positive D hn,weighted_single_edge G B D hn ha edge,
    cost_lt_of_radius_lt _ _ lt notLe⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.singleton_product_cardinal
#print axioms IU16410.SINMetric.weighted_single_edge
#print axioms IU16410.SINMetric.cost_lt_of_radius_lt
#print axioms IU16410.SINMetric.word_cut_of_single_edge
