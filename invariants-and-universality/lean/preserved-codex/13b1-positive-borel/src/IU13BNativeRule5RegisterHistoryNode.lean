import IU13BNativeRule5RegisterHistoryMark

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.HistoryMark
variable {V : ZFCModel.{0}}

/- The literal node, clock, visible raw prefix and padded tree
predicates from IU13BNativePackedGameTree, GStarBinaryClock,
GStarBinaryPrefix and GStarVacuousNode. -/
def PackNode (M : ZFCModel.{0}) (n l r z u p g : M.obj) :=
  M.ordered (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p u)))
    (M.ordered l (M.ordered r z))
def GStarBinaryClock (M : ZFCModel.{0}) (d : M.obj) : Prop :=
  M.Map d M.omega M.omega ∧ M.app d M.empty = M.empty ∧
    (∀ n, M.mem n M.omega →
      M.app d (M.succ n) = M.succ (M.succ (M.app d n))) ∧
    (∀ i j, M.mem i M.omega → M.mem j M.omega → M.mem i j →
      M.mem (M.succ (M.app d i)) (M.app d j)) ∧
    ∀ k, M.mem k M.omega → ∃ n, M.mem n M.omega ∧
      (k = M.app d n ∨ k = M.succ (M.app d n))

def RawPrefix (M : ZFCModel.{0}) (d n l r t : M.obj) : Prop :=
  M.Map t (M.app d n) M.two ∧
  ∀ i, M.mem i n →
    (M.app t (M.app d i) = M.one ↔ M.mem i l) ∧
    (M.app t (M.succ (M.app d i)) = M.one ↔ M.mem i r)

def VacuousNode (M : ZFCModel.{0}) (T L p : M.obj) : Prop :=
  ∃ v n a, p = M.ordered v (M.ordered n a) ∧ M.mem v T ∧ M.mem n M.omega ∧
    M.atPair L v n ∧ M.Map a n M.omega


/-- The packet equality is expanded into ordinary ordered-pair tests for separation. -/
def packedFields (V : ZFCModel.{0}) (v n l r b u p g : V.obj) : Prop :=
  ∃ pg pu left right ord rz bits, pg = V.ordered p g ∧ pu = V.ordered p u ∧
    left = V.ordered n pg ∧ right = V.ordered n pu ∧ ord = V.ordered left right ∧
    rz = V.ordered r b ∧ bits = V.ordered l rz ∧ v = V.ordered ord bits

theorem packed_fields_iff {v n l r b u p g : V.obj} :
    packedFields V v n l r b u p g ↔ v = PackNode V n l r b u p g := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,e⟩
    exact e
  · exact fun e => ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,e⟩

/-- A mark request records the two visible words. Witnesses for a
visible input can be nonunique. A relation retains every compatible
packed witness, as allowed by CodedGStarII. No token or truth test
is used to make this relation. -/
def MarkAt (V : ZFCModel.{0}) (Ω Two One T D c z key mark : V.obj) : Prop :=
  ∃ s t n k l r b u p g v kt a za name,
    key = V.ordered s t ∧ V.mem n Ω ∧ V.atPair D n k ∧
    V.Map s k Two ∧ V.Map t k Ω ∧ V.mem v T ∧ packedFields V v n l r b u p g ∧
    (∀ i, V.mem i n → ∃ e o, V.atPair D i e ∧ o = V.succ e ∧
      (V.atPair s e One ↔ V.mem i l) ∧ (V.atPair s o One ↔ V.mem i r)) ∧
    kt = V.ordered k t ∧ a = V.ordered v kt ∧ za = V.ordered z a ∧
    name = V.pair za za ∧ mark = V.ordered c name

theorem original_node_marks (V : ZFCModel.{0}) (T D c z Codes : V.obj) :
    ∃ Requests Marks,
      (∀ s t k, V.mem k V.omega → V.Map s k V.two → V.Map t k V.omega →
        V.mem (V.ordered s t) Requests) ∧
      V.Rel Requests Codes Marks (MarkAt V V.omega V.two V.one T D c z) := by
  obtain ⟨S,ss⟩ := history_finite_words V V.two
  obtain ⟨W,ww⟩ := history_finite_words V V.omega
  obtain ⟨Requests,p⟩ := V.cartesian S W
  obtain ⟨Marks,m⟩ := V.relate Requests Codes
    (push V.omega (push V.two (push V.one (push T (push D (push c (V.env z)))))))
    (fun q => MarkAt V (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 0) (q 1))
    (by unfold MarkAt packedFields; sets16410)
  refine ⟨Requests,Marks,?_,m⟩
  exact fun s t k kw sm tm => (p _).mpr
    ⟨s,t,(ss _).mpr ⟨k,kw,sm⟩,(ww _).mpr ⟨k,kw,tm⟩,rfl⟩

theorem original_visible_prefix
    {D n l r xs s len : V.obj}
    (clk : GStarBinaryClock V D) (nw : V.mem n V.omega)
    (xm : V.Map xs len V.two) (sm : V.Map s (V.app D n) V.two) (vis : V.sub s xs)
    (bits : ∀ i, V.mem i n →
      (V.app xs (V.app D i) = V.one ↔ V.mem i l) ∧
      (V.app xs (V.succ (V.app D i)) = V.one ↔ V.mem i r)) :
    RawPrefix V D n l r s := by
  refine ⟨sm,?_⟩
  intro i hi
  have iw := V.omega_ord.1 _ nw _ hi
  have odd := clk.2.2.2.1 _ _ iw nw hi
  have even := V.omega_ord.2.1 _ (clk.1.2 _ nw).1 _ odd _ ((V.mem_succ _ _).mpr (.inr rfl))
  rw [← map_at xm (vis _ (sm.2 _ even).2),← map_at xm (vis _ (sm.2 _ odd).2)]
  exact bits _ hi

theorem original_node_mark_read
    {Requests Marks Codes T D c z n l r b u p g k t s v : V.obj}
    (req : ∀ s t k, V.mem k V.omega → V.Map s k V.two → V.Map t k V.omega →
      V.mem (V.ordered s t) Requests)
    (reg : V.Rel Requests Codes Marks (MarkAt V V.omega V.two V.one T D c z))
    (clk : GStarBinaryClock V D) (nw : V.mem n V.omega)
    (step : k = V.app D n) (raw : RawPrefix V D n l r s) (tm : V.Map t k V.omega)
    (eq : v = PackNode V n l r b u p g) (vt : V.mem v T)
    (pc : V.mem (code V c z (V.ordered v (V.ordered k t))) Codes) :
    V.atPair Marks (V.ordered s t) (code V c z (V.ordered v (V.ordered k t))) := by
  subst k
  have dn := clk.1.2 _ nw
  apply (reg.2 _ _ (req _ _ _ dn.1 raw.1 tm) pc).mpr
  refine ⟨s,t,n,_,l,r,b,u,p,g,v,_,_,_,_,rfl,nw,dn.2,raw.1,tm,vt,
    packed_fields_iff.mpr eq,?_,rfl,rfl,rfl,rfl,rfl⟩
  intro i hi
  have iw := V.omega_ord.1 _ nw _ hi
  have odd := clk.2.2.2.1 _ _ iw nw hi
  have even := V.omega_ord.2.1 _ dn.1 _ odd _ ((V.mem_succ _ _).mpr (.inr rfl))
  have read (j) (jk : V.mem j (V.app D n)) : V.atPair s j V.one ↔ V.app s j = V.one :=
    ⟨fun h => map_at raw.1 h,fun e => e ▸ (raw.1.2 _ jk).2⟩
  exact ⟨_,_,(clk.1.2 _ iw).2,rfl,(read _ even).trans (raw.2 _ hi).1,
    (read _ odd).trans (raw.2 _ hi).2⟩

/-- Derive tree membership directly from the packed-node stock and
its clock, for exactly the selected natural word. -/
theorem visible_node_in_tree
    {T D K Tree n k v t : V.obj}
    (clk : GStarBinaryClock V D) (nw : V.mem n V.omega)
    (step : k = V.app D n) (vt : V.mem v T) (tk : V.atPair K v (V.app D n))
    (padded : ∀ p, V.mem p Tree ↔ VacuousNode V T K p) (tm : V.Map t k V.omega) :
    V.mem (V.ordered v (V.ordered k t)) Tree := by
  subst k
  exact (padded _).mpr ⟨v,_,t,rfl,vt,(clk.1.2 _ nw).1,tk,tm⟩

/-- Internally finite t lies in Vδ. It suffices to bound v there.
Select τ past the resulting ordinal, without changing the moving β. -/
theorem node_threshold
    {δ W v k t : V.obj}
    (inc : Inaccessible V δ) (lev : levels V δ W)
    (vd : V.mem v (V.app W δ)) (kw : V.mem k V.omega) (tm : V.Map t k V.omega) :
    ∃ ζ, V.mem ζ δ ∧ ∀ τ, V.mem ζ τ → V.mem τ δ →
      V.mem (V.ordered v (V.ordered k t)) (V.app W τ) := by
  have od := inc.1.1
  have omega := rank_omega_mem inc lev
  have kd := lev.trans od (at_top _ _) _ omega _ kw
  have td := rank_map_mem inc lev kd omega tm
  have pair {x y : V.obj} (xx : V.mem x (V.app W δ)) (yy : V.mem y (V.app W δ)) :=
    rank_limit_closed_ordered lev od (inaccessible_no_last_rank inc) xx yy
  have ad := pair vd (pair kd td)
  obtain ⟨ζ,zd,sub⟩ := (lev.2 _ (at_top _ _) _).mp ad
  exact ⟨ζ,zd,fun _ zτ τd => (lev.2 _ (below_top τd) _).mpr ⟨ζ,zτ,sub⟩⟩

end IU13B1.RankClock.Rule5.HistoryMark
