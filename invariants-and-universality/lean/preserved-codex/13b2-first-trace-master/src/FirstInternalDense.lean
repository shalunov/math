import FirstInternalOrder
/-! Construct the candidate's dense requirements using elementary set
operations. Incompatibility means meeting the complement of the graph
in its domain times the candidate real space. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {U X S p q x B : V.obj}

theorem Roster.touch (R : Roster V U X S) (b : V.mem B U) :
    ∃ D, V.mem D U ∧ ∀ q, V.mem q D ↔ V.mem q S ∧ ∃ t, V.mem t q ∧ V.mem t B := by
  obtain ⟨T,k,h⟩ := R.model.product R.space R.space
  obtain ⟨J,j,w⟩ := R.model.diff k b
  obtain ⟨L,l,d⟩ := R.model.below R.order j
  obtain ⟨D,v,m⟩ := R.model.diff R.order l
  refine ⟨D,v,?_⟩
  intro q
  rw [m,d]
  constructor
  · rintro ⟨a,no⟩
    refine ⟨a,Classical.byContradiction ?_⟩
    intro none
    apply no
    refine ⟨a,?_⟩
    intro t e
    exact (w _).mpr ⟨(h _).mpr (((R.entries _).mp a).2.1 _ e),fun f => none ⟨t,e,f⟩⟩
  · rintro ⟨a,t,e,f⟩
    exact ⟨a,fun g => ((w _).mp (g.2 t e)).2 f⟩

theorem Roster.disagree_set (R : Roster V U X S) (hp : V.mem p S) :
    ∃ D, V.mem D U ∧ ∀ q, V.mem q D ↔ V.mem q S ∧ Clash V q p := by
  obtain ⟨A,a,k⟩ := R.domain hp
  obtain ⟨T,b,m⟩ := R.model.product a R.space
  obtain ⟨B,l,w⟩ := R.model.diff b ((R.entries _).mp hp).1
  obtain ⟨D,d,h⟩ := R.touch l
  refine ⟨D,d,?_⟩
  intro q
  rw [h]
  apply and_congr_right
  intro hq
  constructor
  · rintro ⟨t,e,f⟩
    obtain ⟨j,no⟩ := (w _).mp f
    obtain ⟨x,y,c,_,rfl⟩ := (m _).mp j
    obtain ⟨z,g⟩ := (k _).mp c
    exact ⟨x,y,z,e,g,fun eq => no (eq.symm ▸ g)⟩
  · rintro ⟨x,y,z,e,g,ne⟩
    obtain ⟨i,j,_,v,r⟩ := ((R.entries _).mp hq).2.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
    exact ⟨_,e,(w _).mpr ⟨(product_entry m _ _).mpr ⟨(k _).mpr ⟨z,g⟩,v⟩,
      fun t => ne ((R.ok hp).2.1 x y z t g)⟩⟩

theorem Roster.decision (R : Roster V U X S) (hp : V.mem p S) :
    ∃ D, V.mem D U ∧ Decider V S p D ∧ DenseIn V S D := by
  obtain ⟨B,b,r⟩ := R.disagree_set hp
  obtain ⟨A,a,l⟩ := R.model.above R.order ((R.entries _).mp hp).1
  let D := V.sUnion (V.pair A B)
  have t : Decider V S p D := by
    intro q
    rw [union_iff,l,r]
    exact and_or_left.symm
  refine ⟨D,R.model.merge a b,t,fun _ h => ((t _).mp h).1,?_⟩
  intro q hq
  by_cases e : Clash V q p
  · exact ⟨q,(t _).mpr ⟨hq,.inr e⟩,fun _ v => v⟩
  obtain ⟨_,j,k⟩ := graph_union (R.ok hq) (R.ok hp) e
  exact ⟨_,(t _).mpr ⟨R.union_mem hq hp e,.inl k.2.2⟩,j.2.2⟩

theorem Roster.hit_requirement (R : Roster V U X S) (hx : V.mem x X) :
    ∃ D, V.mem D U ∧ HitSet V S x D ∧ DenseIn V S D := by
  have u := ((R.points _).mp hx).1
  obtain ⟨B,b,k⟩ := R.model.product (R.model.pair u u) R.space
  obtain ⟨D,d,h⟩ := R.touch b
  have t : HitSet V S x D := by
    intro q
    rw [h]
    apply and_congr_right
    intro hq
    constructor
    · rintro ⟨r,m,w⟩
      obtain ⟨i,y,g,_,rfl⟩ := (k r).mp w
      have eq : i = x := ((V.laws.pair_spec _ _ _).mp g).elim id id
      subst i
      exact ⟨y,m⟩
    · rintro ⟨y,e⟩
      obtain ⟨i,j,_,v,r⟩ := ((R.entries _).mp hq).2.1 _ e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
      exact ⟨_,e,(product_entry k _ _).mpr ⟨(V.laws.pair_spec _ _ _).mpr (.inl rfl),v⟩⟩
  refine ⟨D,d,t,fun _ m => ((t _).mp m).1,?_⟩
  intro p hp
  obtain ⟨q,hq,l,w⟩ := R.hit hp hx
  exact ⟨q,(t _).mpr ⟨hq,w⟩,l⟩

end IU13B2.Dyadic.FirstTrace
