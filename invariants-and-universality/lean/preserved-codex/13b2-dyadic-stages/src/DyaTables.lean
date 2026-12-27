import DyaTableKeys
/-! The two actual ground relations, with the prefix and labels used by
Bank13B2. No general Iteration inhabitant is presumed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}



variable {p a b r : V.obj}

theorem decision_refl (A : Stock V) (ha : V.mem a A.Q) (p : V.obj) :
    ForcesEdge V p a a := by
  obtain ⟨s,H,w,rfl⟩ := split_stock A ha
  obtain ⟨sub,n,hn,h⟩ := (A.handsets _).mp w.2.1
  have sm : Count V H := trans (small_of_equinum h) (sub_bound (V.omega_ord.1 _ hn))
  intro r l
  obtain ⟨q,k,d,_⟩ := extend_many (((pres V).edge _ _).mp l).1 sub sm (zero_real V)
  refine ⟨q,_,((pres V).edge _ _).mpr k,rfl,(edge_pair _ _ _ _ _ _ _ _).mpr
    ⟨fun _ e => e,fun _ e => e,?_⟩⟩
  intro x hx
  obtain ⟨y,e⟩ := d _ hx
  exact ⟨y,(inputs k.1 e).2,e,fun _ _ no v hv o => (no ⟨v,hv,o⟩).elim⟩

structure Tables (A : Stock V) where
  W : V.obj
  labelsMap : V.obj
  T : V.obj
  D : V.obj
  mapping : V.Map labelsMap A.Q W
  checked : ∀ a, V.mem a A.Q → Checked V (pres V).carrier a (V.app labelsMap a)
  allowed : ∀ p v, Valid V p →
    (V.atPair T (slot V p) (V.ordered V.one v) ↔ ∃ a, V.mem a A.Q ∧ V.app labelsMap a = v)
  comparison : ∀ p a b, Valid V p → V.mem a A.Q → V.mem b A.Q →
    (V.atPair D (slot V p) (V.ordered V.one (V.ordered (V.app labelsMap a) (V.app labelsMap b))) ↔
      ForcesEdge V p a b)

theorem tables_exist (A : Stock V) : Nonempty (Tables A) := by
  obtain ⟨W,f,m,k⟩ := labels V A.Q
  obtain ⟨B,hB⟩ := V.relate (pres V).carrier W (V.env f)
    (fun s => ∃ a, V.atPair (s 2) a (s 1)) (by int16410)
  change V.Rel (pres V).carrier W B (fun _ v => ∃ a, V.atPair f a v) at hB
  obtain ⟨T,hT⟩ := record_exists V W B
  obtain ⟨Y,hY⟩ := V.cartesian W W
  obtain ⟨E,hE⟩ := V.relate (pres V).carrier Y
    (push f (push (pres V).edges (push V.omega (V.env (C V)))))
    (fun s => ∃ a b u v, V.atPair (s 2) a u ∧ V.atPair (s 2) b v ∧ s 1 = V.ordered u v ∧
      Decides V (s 3) (s 4) (s 5) (s 0) a b)
    (by repeat first | apply dDecides | apply D.atPair | apply D.orderedEq | apply D.some
                     | apply D.both)
  change V.Rel (pres V).carrier Y E (fun p z => ∃ a b u v, V.atPair f a u ∧ V.atPair f b v ∧
    z = V.ordered u v ∧ ForcesEdge V p a b) at hE
  obtain ⟨D,hD⟩ := record_exists V Y E
  refine ⟨W,f,T,D,m,k,?_,?_⟩
  · intro p v hp
    have e := ((pres V).valid _).mpr hp
    constructor
    · intro h
      obtain ⟨q,y,_,hy,_,_,eq⟩ := (hT _ _).mp h
      obtain rfl := (ordered_inj (M := V) eq).2
      obtain ⟨a,b⟩ := (hB.2 _ _ e hy).mp ((record_iff hT hp hy).mp h)
      exact ⟨a,(pair_domain m b).1,map_at m b⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨j,l⟩ := m.2 a ha
      exact (record_iff hT hp j).mpr ((hB.2 _ _ e j).mpr ⟨a,l⟩)
  · intro p a b hp ha hb
    have e := ((pres V).valid _).mpr hp
    have hy := (product_entry hY _ _).mpr ⟨(m.2 _ ha).1,(m.2 _ hb).1⟩
    rw [record_iff hD hp hy,hE.2 _ _ e hy]
    constructor
    · rintro ⟨x,y,u,v,r,t,eq,d⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      have inj (a x) (ha : V.mem a A.Q) (b : V.atPair f x (V.app f a)) : a = x := by
        have c := k _ ha
        have z : Checked V (pres V).carrier x (V.app f a) := map_at m b ▸ k _ (pair_domain m b).1
        exact reflect (pres V) hp c z (agree (pres V) hp c c)
      obtain rfl := inj a x ha r
      obtain rfl := inj b y hb t
      exact d
    · exact fun d => ⟨_,_,_,_,(m.2 _ ha).2,(m.2 _ hb).2,rfl,d⟩

variable {A : Stock V}

theorem Tables.allow (L : Tables A) (h : Prefix V r V.one (slot V p)) (hp : Valid V p) (v : V.obj) :
    allows V L.T r V.one v ↔ ∃ a, V.mem a A.Q ∧ V.app L.labelsMap a = v :=
  (allows_iff h).trans (L.allowed p v hp)

theorem Tables.extend (L : Tables A) (h : Prefix V r V.one (slot V p)) (hp : Valid V p)
    (ha : V.mem a A.Q) (hb : V.mem b A.Q) :
    extendsAt V L.D r V.one (V.app L.labelsMap a) (V.app L.labelsMap b) ↔ ForcesEdge V p a b := by
  rw [extends_iff h,L.comparison _ _ _ hp ha hb]
  refine ⟨fun t => t.elim ?_ id,Or.inr⟩
  intro e
  have ca := L.checked _ ha
  have cb := L.checked _ hb
  rw [← e] at cb
  have eq := reflect (pres V) hp ca cb (agree (pres V) hp ca ca)
  subst b
  exact decision_refl A ha _

theorem Tables.read (L : Tables A) {G : Set V.obj} (g : Generic (first V) G)
    (ha : V.mem a A.Q) (hb : V.mem b A.Q) :
    (successor A g).below (g.name (V.app L.labelsMap a)) (g.name (V.app L.labelsMap b)) ↔
      ∃ p ∈ G, extendsAt V L.D (slot V p) V.one (V.app L.labelsMap a) (V.app L.labelsMap b) := by
  rw [← check_eq (pres V) g (L.checked _ ha),← check_eq (pres V) g (L.checked _ hb)]
  apply (generic_decisions A g ha hb).trans
  exact exists_congr fun p => and_congr_right fun hp =>
    (L.extend (slot_prefix _ _) (g.valid p hp) ha hb).symm

end IU13B2.Dyadic
