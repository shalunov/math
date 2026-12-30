import IU13BNativeRule5Parse
import IU13BNativeRule5RegisterHistoryMark

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
open HistoryMark
variable {V : ZFCModel.{0}}

/-- A single name stock, independent of t and the assignment. Each
dictionary has a domain covered by some internally finite prefix
of the address map. The prefix bound is allowed to vary with m. -/
def FiniteNames (V : ZFCModel.{0}) (EncName Pool Names : V.obj) :=
  ∀ m, V.mem m Names ↔ ∃ n D, V.mem n V.omega ∧ V.Map m D Pool ∧
    ∀ j, V.mem j D → ∃ l, V.mem l n ∧ V.atPair EncName l j

variable {EncName Pool Names U Low t Vt : V.obj}

theorem finite_names_stock (V : ZFCModel.{0}) (Pool : V.obj) {EncName : V.obj}
    (en : V.Map EncName V.omega V.omega) :
    ∃ Names, FiniteNames V EncName Pool Names := by
  obtain ⟨P,prod⟩ := V.cartesian V.omega Pool
  obtain ⟨N,c⟩ := V.cut (V.power P) (push V.omega (push Pool (V.env EncName)))
    (fun s => ∃ n D, V.mem n (s 1) ∧ V.Map (s 0) D (s 2) ∧
      ∀ j, V.mem j D → ∃ l, V.mem l n ∧ V.atPair (s 3) l j) (by sets16410)
  refine ⟨N,fun m => (c m).trans ⟨And.right,fun a => ⟨?_,a⟩⟩⟩
  obtain ⟨n,D,_,mm,dom⟩ := a
  apply (V.laws.power_spec _ _).mpr
  intro x xm
  obtain ⟨i,id,rfl⟩ := mm.1 _ xm
  obtain ⟨l,_,li⟩ := dom i id
  exact (prod _).mpr ⟨i,_,(pair_domain en li).2,(mm.2 _ id).1,rfl⟩

theorem FiniteNames.bound (names : FiniteNames V EncName Pool Names)
    (en : V.Map EncName V.omega V.omega) :
    ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool := by
  intro m mn
  obtain ⟨_,D,_,mm,dom⟩ := (names m).mp mn
  refine ⟨D,?_,mm⟩
  intro i id
  obtain ⟨_,_,li⟩ := dom i id
  exact (pair_domain en li).2

theorem FiniteNames.singleton (stock : FiniteNames V EncName Pool Names)
    {l z a : V.obj} (lw : V.mem l V.omega)
    (slot : V.atPair EncName l z) (ap : V.mem a Pool) :
    V.mem (names V z a) Names := by
  refine (stock _).mpr ⟨_,_,V.laws.infinity.1.2 _ lw,name_map ap,?_⟩
  intro i iz
  have eq : i = z := ((V.laws.pair_spec _ _ _).mp iz).elim id id
  exact ⟨l,(V.mem_succ _ _).mpr (.inr rfl),eq.symm ▸ slot⟩

theorem canonical_iff (stock : FiniteNames V EncName Pool Names)
    (en : V.Map EncName V.omega V.omega) (power : V.sub (V.power V.omega) U)
    (target : ∀ x, V.mem x Vt ∨ x = t → V.mem x Pool ∧ V.mem x Low)
    (m : V.obj) :
    CanonicalName V U V.omega Low EncName t Vt m ↔
      V.mem m Names ∧ ∀ j x, V.atPair m j x → V.mem x Vt ∨ x = t := by
  constructor
  · rintro ⟨n,nw,D,_,mm,each⟩
    have admissible (j x : V.obj) (jx : V.atPair m j x) : V.mem x Vt ∨ x = t :=
      (each j (pair_domain mm jx).1).2 _ (pair_domain mm jx).2 jx
    refine ⟨(stock _).mpr ⟨_,_,nw,⟨mm.1,?_⟩,fun _ jd => (each _ jd).1⟩,admissible⟩
    intro i id
    exact ⟨(target _ (admissible _ _ (mm.2 _ id).2)).1,(mm.2 _ id).2⟩
  · rintro ⟨mn,admissible⟩
    obtain ⟨n,D,nw,mm,each⟩ := (stock _).mp mn
    have du : V.mem D U := by
      apply power
      apply (V.laws.power_spec _ _).mpr
      intro j jd
      obtain ⟨_,_,lj⟩ := each j jd
      exact (pair_domain en lj).2
    refine ⟨n,nw,D,du,⟨mm.1,?_⟩,fun j jd => ⟨each _ jd,fun x _ hx => admissible _ _ hx⟩⟩
    intro i id
    exact ⟨(target _ (admissible _ _ (mm.2 _ id).2)).2,(mm.2 _ id).2⟩

/-- Exact identification at a single row. Names are supplied by the
finite registry, while the original clipping is on packets. -/
theorem packets_of_cut {Raw Codes F Free L C q : V.obj}
    (tr : V.isTrans U) (power : V.sub (V.power V.omega) U)
    (stock : FiniteNames V EncName Pool Names) (en : V.Map EncName V.omega V.omega)
    (target : ∀ x, V.mem x Vt ∨ x = t → V.mem x Pool ∧ V.mem x Low)
    (prod : V.Product Raw Names Codes)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (full : ∀ p, V.mem p L ↔ V.mem p Codes ∧ ordinaryFrozenLanguagePair V Vt t p)
    (cut : ∀ p, V.mem p C ↔ V.mem p L ∧ Rule5FreeInPrefix V Free p q) :
    Packets V U V.omega Low EncName t Vt Raw F q C := by
  intro p pu
  rw [cut,full]
  constructor
  · rintro ⟨⟨pc,c,m,rfl,scope⟩,free⟩
    obtain ⟨c',m',cr,mn,eq⟩ := (prod _).mp pc
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact ⟨c,cr,m,(parse_pair tr pu).2,rfl,(canonical_iff stock en power target m).mpr
      ⟨mn,scope⟩,fun i iw fi => free i ((lift _ _ cr mn i).mpr ⟨iw,fi⟩)⟩
  · rintro ⟨c,cr,m,_,rfl,can,free⟩
    obtain ⟨mn,scope⟩ := (canonical_iff stock en power target m).mp can
    refine ⟨⟨(prod _).mpr ⟨_,_,cr,mn,rfl⟩,_,_,rfl,scope⟩,?_⟩
    intro i hit
    obtain ⟨iw,fi⟩ := (lift _ _ cr mn i).mp hit
    exact free i iw fi

theorem packets_at {δ W θ Tower β Raw Codes F Free L Lq q : V.obj}
    (d : Inaccessible V δ) (h : levels V δ W)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (bt : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β)
    (stock : FiniteNames V EncName Pool Names) (en : V.Map EncName V.omega V.omega)
    (pool : V.sub (V.app W δ) Pool) (prod : V.Product Raw Names Codes)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (full : ∀ t, V.mem t δ → ∀ p, V.mem p (V.app L t) ↔
      V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W t) t p)
    (cut : ∀ t, V.mem t δ → ∀ p, V.mem p (V.app Lq t) ↔
      V.mem p (V.app L t) ∧ Rule5FreeInPrefix V Free p q) :
    ∀ t, V.mem t δ → Packets V (V.app Tower (V.succ β)) V.omega (V.app Tower β)
      EncName t (V.app W t) Raw F q (V.app Lq t) := by
  intro t td
  have bθ := below_top (below_le o bt (at_top _ _))
  have dθ := below_le o bt (below_top db)
  have incl : V.sub (V.app W δ) (V.app Tower β) := by
    rw [← w.agree h o (below_top dθ) (at_top _ _)]
    exact w.mono o bθ db
  have tr := w.trans o bt
  have power : V.sub (V.power V.omega) (V.app Tower (V.succ β)) :=
    tr _ (w.mono o bt (at_top _ _) _ (incl _ (rank_power_mem d h (rank_omega_mem d h))))
  refine packets_of_cut tr power stock en ?_ prod lift (full t td) (cut t td)
  intro x hx
  have xd : V.mem x (V.app W δ) := hx.elim (h.mono d.1.1 (at_top _ _) td x)
    (fun eq => eq.symm ▸ h.ordinals d.1.1 (at_top _ _) _ td)
  exact ⟨pool _ xd,incl _ xd⟩

end IU13B1.RankClock.Rule5.Scope
