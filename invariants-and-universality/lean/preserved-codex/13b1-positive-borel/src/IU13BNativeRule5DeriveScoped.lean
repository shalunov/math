import IU13BNativeRule5DerivePair
import IU13BNativeRule5ScopedQuotient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


theorem derive_support_scope {Ambient n K D : V.obj}
    (s : SupportStock V n K D) : Scope.Support V Ambient n K D :=
  fun _ _ => (s _).trans supportMap_iff

theorem derive_support_eq {Ambient n K D D' : V.obj}
    (tr : V.isTrans Ambient) (ds : V.mem D Ambient) (d's : V.mem D' Ambient)
    (stock : SupportStock V n K D) (sc : Scope.Support V Ambient n K D') : D' = D := by
  apply V.laws.ext
  intro z
  have read (zs : V.mem z Ambient) := (sc z zs).trans ((stock z).trans supportMap_iff).symm
  exact ⟨fun h => (read (tr _ d's _ h)).mp h,fun h => (read (tr _ ds _ h)).mpr h⟩

theorem derive_tower_keys {Ambient δ H τ j N L Wr I E U : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans Ambient) (inc : V.sub (V.app H δ) Ambient)
    (nr : V.mem N (V.app H δ)) (nm : V.Map N V.omega Wr)
    (ns : ∀ n, V.mem n V.omega → SupportStock V n τ (V.app N n))
    (tower : ActualDerivedTower V N L j I E U) :
    Scope.TowerKeys V Ambient V.omega τ I := by
  have tr₀ := h.trans d.1.1 (at_top _ _)
  have dn (n) (nw : V.mem n V.omega) := derived_edge_mem tr₀ nr (nm.2 _ nw).2
  intro p _
  rw [tower.keys]
  constructor
  · rintro ⟨n,B,D,nw,nd,bs,eq⟩
    rw [← map_at nm nd] at bs
    exact ⟨n,nw,_,inc _ (dn _ nw),B,inc _ (rank_subset_mem h (dn _ nw) bs),
      derive_support_scope (ns _ nw),bs,eq⟩
  · rintro ⟨n,nw,D,ds,B,_,st,bs,eq⟩
    rw [derive_support_eq tr (inc _ (dn _ nw)) ds (ns _ nw) st] at bs
    exact ⟨n,B,_,nw,(nm.2 _ nw).2,bs,eq⟩

theorem derived_unary_seed_unique {S A z a : V.obj}
    (stock : SupportStock V V.one A S) (zs : V.mem z S) (za : V.atPair z V.empty a) :
    z = unarySeed V a := by
  have m := supportMap_iff.mp ((stock _).mp zs)
  apply V.laws.ext
  intro t
  constructor
  · intro tz
    obtain ⟨i,ii,rfl⟩ := m.1 _ tz
    have eq := ((V.mem_succ _ _).mp ii).resolve_left (V.laws.empty_spec _)
    subst i
    rw [map_at m za]
    exact unary_entry V a
  · intro p
    have eq := ((V.laws.pair_spec _ _ _).mp p).elim id id
    rw [eq]
    exact za

/-- Exact interpretation of the unary domain test used by
Scope.Representative, including the converse for any coded witness. -/
theorem derive_seed_member_iff {δ H Ambient X Y j τ α A N L I E U D a : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans Ambient) (incl : V.sub (V.app H δ) Ambient)
    (td : V.mem τ δ) (ha : Inaccessible V α) (wa : levels V α A)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (low : V.sub α (V.app j τ))
    (load : V.sub (V.app A α) Y)
    (ns : SupportStock V V.one τ (V.app N V.one))
    (ls : SupportStock V V.one α (V.app L V.one))
    (er : V.mem E (V.app H δ)) (tower : ActualDerivedTower V N L j I E U)
    (nm : V.atPair N V.one (V.app N V.one))
    (ds : V.sub D τ) (aa : V.mem a α) :
    Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D) := by
  have kr := h.ordinals d.1.1 (at_top _ _) _ td
  have dr := rank_subset_mem h kr ds
  have w1 : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  obtain ⟨B,_,_,wr,bm,_,bst⟩ := derived_support_roster d h dr
  have stock := bst V.one w1
  have tr₀ := h.trans d.1.1 (at_top _ _)
  have br := tr₀ _ wr _ (bm.2 _ w1).1
  have bs : V.sub (V.app B V.one) (V.app N V.one) := by
    intro z zB
    have m := supportMap_iff.mp ((stock _).mp zB)
    exact (ns _).mpr (supportMap_iff.mpr ⟨m.1,fun i ii => ⟨ds _ (m.2 _ ii).1,(m.2 _ ii).2⟩⟩)
  have eq (x) (_ : V.mem x τ) : V.mem (unarySeed V x) (V.app B V.one) ↔ V.mem x D :=
    ⟨fun xb => (pair_domain (supportMap_iff.mp ((stock _).mp xb)) (unary_entry V x)).2,
      unary_in_stock stock⟩
  have ord := wa.ordinals ha.1.1 (at_top _ _)
  have z := ord _ (ha.1.1.1 _ ha.2.1 _ V.laws.infinity.1.1)
  have p := rank_limit_closed_ordered wa ha.1.1 (inaccessible_no_last_rank ha) z (ord _ aa)
  have seed := derive_unary_transfer e tx ty (inc _ kr) (inc _ br) (inc _ dr) eq (low _ aa)
    (load _ (rank_pair_mem ha wa p p))
  have se := tower.read _ w1 _ bs (unarySeed V a)
  rw [and_iff_right (unary_in_stock ls aa),seed] at se
  have key := (tower.keys (V.ordered V.one (V.app B V.one))).mpr ⟨_,_,_,w1,nm,bs,rfl⟩
  have hit := (tower.map.2 _ key).2
  have tt := incl _ (derived_edge_mem tr₀ er hit)
  constructor
  · rintro ⟨D',du,T,_,s,_,st,⟨q,_,rfl,qt⟩,sz,sa⟩
    rw [derive_support_eq tr (incl _ br) du stock st] at qt
    rw [← map_at tower.map qt] at sz
    have sl := ((tower.read _ w1 _ bs _).mp sz).1
    rw [derived_unary_seed_unique ls sl sa] at sz
    exact se.mp sz
  · intro ajd
    have sz := se.mpr ajd
    have one := tr₀ _ (rank_omega_mem d h) _ w1
    exact ⟨_,incl _ br,_,tt,_,tr _ tt _ sz,derive_support_scope stock,
      ⟨_,incl _ (rank_limit_closed_ordered h d.1.1 (inaccessible_no_last_rank d) one br),rfl,hit⟩,
      sz,unary_entry V a⟩

end IU13B1.RankClock.Rule5
