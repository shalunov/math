import IU13BNativeRule5TwoRanks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000

/- Local versions of SharpLiteralDef, SharpCodeDecode and SharpCodeGrammar.
Rows are appended in postorder, so the identity map on omega is a parser
rank certificate. Only the ordinary membership fragment is emitted. -/
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}

def tag (V : ZFCModel.{0}) : Nat → V.obj
  | 0 => V.empty
  | n+1 => V.succ (tag V n)

def child (V : ZFCModel.{0}) :=
  V.sUnion (V.pair (V.pair (tag V 5) (tag V 6)) (V.singleton (tag V 7)))

/-- The six literal grammar profiles. Equality and membership each use
two index slots, marked predicate and ∀ one, implication two, false none. -/
def masks (V : ZFCModel.{0}) :=
  V.sUnion (V.sUnion (V.pair
    (V.pair (V.pair V.empty (V.pair (tag V 0) (tag V 1)))
      (V.pair (V.pair (tag V 2) (tag V 3)) (V.singleton (tag V 4))))
    (V.singleton (V.pair (V.pair (tag V 5) (tag V 6)) (V.singleton (tag V 7))))))

def edge (V : ZFCModel.{0}) (e tag i j : V.obj) : Prop :=
  ∃ a, V.atPair e tag a ∧ V.atPair a i j

/-- Parser record rank test. Only connective tags are required to
decrease; an atomic operand such as a variable index need not. -/
def ranked (V : ZFCModel.{0}) (Child e k : V.obj) : Prop :=
  ∀ tag i j n m, V.mem tag Child → edge V e tag i j →
    V.atPair k i n → V.atPair k j m → V.mem m n

def grammar (V : ZFCModel.{0}) (Tags Masks e : V.obj) : Prop :=
  (∀ tag i j k, V.mem tag Tags → edge V e tag i j →
    edge V e tag i k → j = k) ∧
  ∀ i, V.mem i V.omega → ∃ m, V.mem m Masks ∧
    ∀ t, V.mem t Tags → ((∃ j, edge V e t i j) ↔ V.mem t m)

def raw (V : ZFCModel.{0}) (e k i : V.obj) := V.ordered (V.ordered e k) i

def Syntax (V : ZFCModel.{0}) (P Raw : V.obj) :=
  V.Product V.omega V.omega P ∧
  ∀ c, V.mem c Raw ↔ ∃ e k i, V.Map e V.omega (V.power P) ∧
    V.Map k V.omega V.omega ∧ V.mem i V.omega ∧ c = raw V e k i ∧
    ranked V (child V) e k ∧ grammar V V.omega (masks V) e

def Identity (V : ZFCModel.{0}) (k : V.obj) :=
  V.Map k V.omega V.omega ∧ ∀ i, V.mem i V.omega → V.app k i = i

theorem identity_exists (V : ZFCModel.{0}) : ∃ k, Identity V k := by
  obtain ⟨k,rel⟩ := V.relate V.omega V.omega (V.env V.empty) (fun s => s 1 = s 0)
    (by sets16410)
  exact ⟨k,rel.map (fun i iw => ⟨i,iw,rfl,fun _ _ e => e⟩)⟩

theorem tag_nat (V : ZFCModel.{0}) (i : Nat) : V.mem (tag V i) V.omega := by
  induction i with
  | zero => exact V.laws.infinity.1.1
  | succ n ih => exact V.laws.infinity.1.2 _ ih

theorem tag_inj {i j : Nat} (eq : tag V i = tag V j) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ n => exact (V.succ_ne _ eq.symm).elim
  | succ i ih =>
    cases j with
    | zero => exact (V.succ_ne _ eq).elim
    | succ j => exact congrArg Nat.succ (ih (V.succ_inj (tag_nat _ i) (tag_nat _ j) eq))

theorem mem_child {x : V.obj} (hx : V.mem x (child V)) :
    x = tag V 5 ∨ x = tag V 6 ∨ x = tag V 7 := by
  obtain ⟨a,ha,h⟩ := (V.laws.union_spec _ _).mp hx
  rcases (V.laws.pair_spec _ _ _).mp ha with rfl | rfl
  · exact ((V.laws.pair_spec _ _ _).mp h).elim Or.inl (fun p => .inr (.inl p))
  · exact .inr (.inr (((V.laws.pair_spec _ _ _).mp h).elim id id))

theorem literal_masks (V : ZFCModel.{0}) :
    V.mem V.empty (masks V) ∧ V.mem (V.pair (tag V 0) (tag V 1)) (masks V) ∧
    V.mem (V.pair (tag V 2) (tag V 3)) (masks V) ∧
    V.mem (V.pair (tag V 5) (tag V 6)) (masks V) ∧ V.mem (V.singleton (tag V 7)) (masks V) := by
  have u (a b c d x : V.obj) (h : V.mem x a ∨ V.mem x b ∨ V.mem x c ∨ V.mem x d) :
      V.mem x (V.sUnion (V.sUnion (V.pair (V.pair a b) (V.pair c d)))) := by
    apply (V.laws.union_spec _ _).mpr
    rcases h with h|h|h|h
    · exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
        (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,h⟩
    · exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
        (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,h⟩
    · exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
        (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,h⟩
    · exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
        (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,h⟩
  exact ⟨u _ _ _ _ _ (.inl ((V.laws.pair_spec _ _ _).mpr (.inl rfl))),
    u _ _ _ _ _ (.inl ((V.laws.pair_spec _ _ _).mpr (.inr rfl))),
    u _ _ _ _ _ (.inr (.inl ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))),
    u _ _ _ _ _ (.inr (.inr (.inl ((V.laws.pair_spec _ _ _).mpr (.inl rfl))))),
    u _ _ _ _ _ (.inr (.inr (.inl ((V.laws.pair_spec _ _ _).mpr (.inr rfl)))))⟩

/-- The blank rows above the allocated prefix are literal falsehoods. -/
def Program (V : ZFCModel.{0}) (Raw k e n : V.obj) :=
  V.mem n V.omega ∧ V.mem (raw V e k V.empty) Raw ∧
    ∀ t i j, edge V e t i j → V.mem i n

def Extends (V : ZFCModel.{0}) (e n E : V.obj) :=
  ∀ i, V.mem i n → ∀ t j, edge V E t i j ↔ edge V e t i j

def Row (V : ZFCModel.{0}) (e i : V.obj) (D : V.obj → V.obj → Prop) :=
  ∀ t j, edge V e t i j ↔ D t j

def Bit (a b x y : V.obj) (t j : V.obj) := (t = a ∧ j = x) ∨ (t = b ∧ j = y)

variable {P Raw k e n : V.obj}

theorem unpack (sy : Syntax V P Raw) (p : Program V Raw k e n) :
    V.Map e V.omega (V.power P) ∧ ranked V (child V) e k ∧ grammar V V.omega (masks V) e := by
  obtain ⟨e',k',i',m,_,_,eq,r,g⟩ := (sy.2 _).mp p.2.1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ordered_inj (M := V) eq).1
  exact ⟨m,r,g⟩

theorem root (sy : Syntax V P Raw) (id : Identity V k) (p : Program V Raw k e n)
    {i : V.obj} (iw : V.mem i V.omega) : V.mem (raw V e k i) Raw := by
  obtain ⟨m,r,g⟩ := unpack sy p
  exact (sy.2 _).mpr ⟨_,_,_,m,id.1,iw,rfl,r,g⟩

theorem edge_bounds (prod : V.Product V.omega V.omega P)
    (em : V.Map e V.omega (V.power P)) {t i j : V.obj} (a : edge V e t i j) :
    V.mem t V.omega ∧ V.mem i V.omega ∧ V.mem j V.omega := by
  obtain ⟨s,ts,ij⟩ := a
  obtain ⟨tw,sp⟩ := pair_domain em ts
  obtain ⟨i',j',iw,jw,eq⟩ := (prod _).mp ((V.laws.power_spec _ _).mp sp _ ij)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  exact ⟨tw,iw,jw⟩

theorem blank (sy : Syntax V P Raw) (id : Identity V k) :
    ∃ E, Program V Raw k E V.empty := by
  obtain ⟨E,h⟩ := V.relate V.omega (V.power P) (V.env V.empty) (fun s => s 1 = s 2)
    (by sets16410)
  have empty : V.mem V.empty (V.power P) :=
    (V.laws.power_spec _ _).mpr (fun _ hx => (V.laws.empty_spec _ hx).elim)
  obtain ⟨m,b⟩ := h.map (fun _ _ => ⟨_,empty,rfl,fun _ _ a => a⟩)
  have no (t i j : V.obj) (a : edge V E t i j) : False := by
    obtain ⟨s,ts,ij⟩ := a
    have eq : s = V.empty := (map_at m ts).symm.trans (b _ (pair_domain m ts).1)
    exact V.laws.empty_spec _ (eq ▸ ij)
  refine ⟨E,V.laws.infinity.1.1,(sy.2 _).mpr ⟨_,_,_,m,id.1,V.laws.infinity.1.1,rfl,?_,?_,?_⟩,
    fun _ _ _ a => (no _ _ _ a).elim⟩
  · exact fun _ _ _ _ _ _ a => (no _ _ _ a).elim
  · exact fun _ _ _ _ _ a => (no _ _ _ a).elim
  · exact fun i _ => ⟨_,(literal_masks V).1,fun _ _ =>
      ⟨fun ⟨_,a⟩ => (no _ _ _ a).elim,fun a => (V.laws.empty_spec _ a).elim⟩⟩

theorem append (sy : Syntax V P Raw) (id : Identity V k) (p : Program V Raw k e n)
    {a b x y : V.obj} (aw : V.mem a V.omega) (bw : V.mem b V.omega)
    (xw : V.mem x V.omega) (yw : V.mem y V.omega)
    (mask : V.mem (V.pair a b) (masks V))
    (uniq : a = b → x = y)
    (lx : V.mem a (child V) → V.mem x n) (ly : V.mem b (child V) → V.mem y n) :
    ∃ E, Program V Raw k E (V.succ n) ∧ Extends V e n E ∧
      Row V E n (Bit (V:=V) a b x y) := by
  obtain ⟨em,r,g⟩ := unpack sy p
  obtain ⟨E,h⟩ := V.relate V.omega (V.power P)
    (push P (push e (push n (push a (push b (push x (V.env y)))))))
    (fun s => ∀ z, V.mem z (s 1) ↔ V.mem z (s 2) ∧
      ∃ i j, z = V.ordered i j ∧ (edge V (s 3) (s 0) i j ∨
        i = s 4 ∧ ((s 0 = s 5 ∧ j = s 7) ∨ (s 0 = s 6 ∧ j = s 8))))
    (by unfold edge; sets16410)
  change V.Rel V.omega (V.power P) E (fun t X => ∀ z, V.mem z X ↔ V.mem z P ∧
    ∃ i j, z = V.ordered i j ∧ (edge V e t i j ∨ i = n ∧ Bit (V:=V) a b x y t j)) at h
  obtain ⟨m,bits⟩ := h.map (by
    intro t tw
    obtain ⟨X,cut⟩ := V.cut P (push e (push t (push n (push a (push b (push x (V.env y)))))))
      (fun s => ∃ i j, s 0 = V.ordered i j ∧ (edge V (s 1) (s 2) i j ∨
        i = s 3 ∧ ((s 2 = s 4 ∧ j = s 6) ∨ (s 2 = s 5 ∧ j = s 7))))
      (by unfold edge; sets16410)
    exact ⟨X,(V.laws.power_spec _ _).mpr (fun _ q => ((cut _).mp q).1),cut,
      fun Z _ hh => V.laws.ext _ _ fun z => (hh z).trans (cut z).symm⟩)
  have rows (t i j : V.obj) : edge V E t i j ↔
      edge V e t i j ∨ i = n ∧ Bit (V:=V) a b x y t j := by
    constructor
    · rintro ⟨X,tX,ij⟩
      rw [←map_at m tX] at ij
      obtain ⟨_,u,v,eq,f⟩ := (bits _ (pair_domain m tX).1 _).mp ij
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact f
    · intro z
      have w : V.mem t V.omega ∧ V.mem i V.omega ∧ V.mem j V.omega := by
        rcases z with he | ⟨rfl,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
        · exact edge_bounds sy.1 em he
        · exact ⟨aw,p.1,xw⟩
        · exact ⟨bw,p.1,yw⟩
      exact ⟨_,(m.2 _ w.1).2,(bits _ w.1 _).mpr
        ⟨(sy.1 _).mpr ⟨_,_,w.2.1,w.2.2,rfl⟩,_,_,rfl,z⟩⟩
  have ext (i : V.obj) (ne : i ≠ n) (t j : V.obj) :
      edge V E t i j ↔ edge V e t i j :=
    (rows _ _ _).trans ⟨fun z => z.elim (fun x => x) (fun q => (ne q.1).elim),Or.inl⟩
  have row : Row V E n (Bit (V:=V) a b x y) := fun t j =>
    (rows _ _ _).trans ⟨fun z => z.elim
      (fun he => (not_self V _ (p.2.2 _ _ _ he)).elim) And.right,fun z => .inr ⟨rfl,z⟩⟩
  have ik (i u : V.obj) (iu : V.atPair k i u) : i = u :=
    (id.2 _ (pair_domain id.1 iu).1).symm.trans (map_at id.1 iu)
  refine ⟨E,⟨V.laws.infinity.1.2 _ p.1,(sy.2 _).mpr
    ⟨_,_,_,m,id.1,V.laws.infinity.1.1,rfl,?_,?_,?_⟩,?_⟩,?_,row⟩
  · intro t i j u v tc he iu jv
    rcases (rows _ _ _).mp he with old | ⟨rfl,new⟩
    · exact r _ _ _ _ _ tc old iu jv
    rw [←ik _ _ iu,←ik _ _ jv]
    rcases new with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact lx tc
    · exact ly tc
  · intro t i j j' tw ej ej'
    by_cases ne : i = n
    · subst i
      rcases (row _ _).mp ej with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases (row _ _).mp ej' with ⟨hh,rfl⟩|⟨hh,rfl⟩
      · rfl
      · exact uniq hh
      · exact (uniq hh.symm).symm
      · rfl
    exact g.1 _ _ _ _ tw ((ext i ne _ _).mp ej) ((ext i ne _ _).mp ej')
  · intro i iw
    by_cases ne : i = n
    · subst i
      refine ⟨_,mask,fun t _ => ?_⟩
      rw [V.laws.pair_spec]
      exact ⟨fun ⟨j,hj⟩ => ((row _ _).mp hj).elim (fun u => .inl u.1) (fun u => .inr u.1),
        fun z => z.elim (fun eq => ⟨x,(row _ _).mpr (.inl ⟨eq,rfl⟩)⟩)
          (fun eq => ⟨y,(row _ _).mpr (.inr ⟨eq,rfl⟩)⟩)⟩
    obtain ⟨s,sm,d⟩ := g.2 i iw
    exact ⟨s,sm,fun t tw => (exists_congr (ext i ne t)).trans (d _ tw)⟩
  · intro t i j ej
    exact (V.mem_succ _ _).mpr (((rows _ _ _).mp ej).elim (fun z => .inl (p.2.2 _ _ _ z))
      (fun z => .inr z.1))
  · exact fun i hi => ext i (fun eq => not_self V _ (eq ▸ hi))

end IU13B1.RankClock.Rule5.Frame
