import SharpActualEMOffTail
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {v W i b n s t k x : V.obj} {P : V.obj → Prop}

/-- Find the first position above x by internal Foundation, with n as
the endpoint when all entries lie below x. -/
private theorem emTupleGapCut (ov : V.Ordinal v) (on : V.Ordinal n)
    (ls : sharpEMFrameLater V W P i n s)
    (sv : ∀ h, V.mem h n → V.mem (V.app s h) v)
    (xv : V.mem x v) (fresh : ∀ h, V.mem h n → x ≠ V.app s h) :
    ∃ m, V.mem m (V.succ n) ∧ ∀ h, V.mem h n →
      (V.mem h m → V.mem (V.app s h) x) ∧ (¬ V.mem h m → V.mem x (V.app s h)) := by
  obtain ⟨B,cut⟩ := V.cut (V.succ n) (push n (push s (V.env x)))
    (fun u => u 0 = u 1 ∨ ∃ z, V.atPair (u 2) (u 0) z ∧ V.mem (u 3) z) (by int16410)
  change ∀ h, V.mem h B ↔ V.mem h (V.succ n) ∧
    (h = n ∨ ∃ z, V.atPair s h z ∧ V.mem x z) at cut
  have nb := (cut n).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),.inl rfl⟩
  obtain ⟨m,mb,least⟩ := V.laws.foundation B (nonempty_set nb)
  obtain ⟨ms,hit⟩ := (cut m).mp mb
  refine ⟨m,ms,fun h hn => ⟨?_,?_⟩⟩
  · intro hm
    rcases ov.2.2 _ _ xv (sv h hn) with e|xh|hx
    · exact (fresh _ hn e).elim
    · exact (least _ hm ((cut h).mpr ⟨(V.mem_succ _ _).mpr (.inl hn),
        .inr ⟨_,(ls.1.2 _ hn).2,xh⟩⟩)).elim
    · exact hx
  · intro nh
    rcases (V.mem_succ _ _).mp ms with mn|eq
    case inr => exact (nh (eq.symm ▸ hn)).elim
    obtain ⟨z,mz,xz⟩ := hit.resolve_left (fun e => IU16410.not_self V _ (e ▸ mn))
    have xm : V.mem x (V.app s m) := (map_at ls.1 mz).symm ▸ xz
    rcases on.2.2 _ _ hn mn with eq|hm|mh
    · exact eq.symm ▸ xm
    · exact (nh hm).elim
    · exact (ord_mem ov (sv _ hn)).1 _ (ls.2.2 _ _ mn hn mh) _ xm

private theorem emTupleGapSucc {r a : V.obj} (oa : V.Ordinal a)
    (lim : ¬ ∃ z, V.mem z a ∧ a = V.succ z) (ra : V.mem r a) : V.mem (V.succ r) a :=
  (sharp_em_succ_le (ord_mem oa ra) oa ra).resolve_left (fun e => lim ⟨r,ra,e.symm⟩)

/-- Fill an arbitrary cut in the second tuple. At zero the lower bound
b suffices. Otherwise take the successor of the preceding entry. -/
private theorem emTupleGapFill (ov : V.Ordinal v) (lv : ¬ ∃ z, V.mem z v ∧ v = V.succ z)
    (ord : ∀ z, P z → V.Ordinal z ∧ V.mem z v ∧ ¬ ∃ q, V.mem q z ∧ z = V.succ q)
    (pi : P i) (bi : V.mem b i) (nw : V.mem n V.omega)
    (lt : sharpEMFrameLater V W P i n t) {m : V.obj} (ms : V.mem m (V.succ n)) :
    ∃ y, V.mem y v ∧ V.mem b y ∧ ∀ h, V.mem h n →
      (V.mem h m → V.mem (V.app t h) y) ∧ (¬ V.mem h m → V.mem y (V.app t h)) := by
  have on := ord_mem V.omega_ord nw
  obtain ⟨_,iv,_⟩ := ord _ pi
  have entry (h) (hn : V.mem h n) := ord _ (lt.2.1 h hn).1
  have below (h) (hn : V.mem h n) : V.mem b (V.app t h) := by
    rcases ov.2.2 _ _ iv (entry _ hn).2.1 with eq|ih|hi
    · exact eq ▸ bi
    · exact (entry _ hn).1.1 _ ih _ bi
    · exact ((lt.2.1 _ hn).2 hi).elim
  have mw := V.omega_ord.1 _ (V.laws.infinity.1.2 _ nw) _ ms
  rcases V.pred m mw with rfl|⟨r,_,rfl⟩
  · refine ⟨_,emTupleGapSucc ov lv (ov.1 _ iv _ bi),(V.mem_succ _ _).mpr (.inr rfl),?_⟩
    intro h hn
    exact ⟨fun he => (V.laws.empty_spec _ he).elim,
      fun _ => emTupleGapSucc (entry _ hn).1 (entry _ hn).2.2 (below _ hn)⟩
  have rr : V.mem r (V.succ r) := (V.mem_succ _ _).mpr (.inr rfl)
  have rn : V.mem r n := ((V.mem_succ _ _).mp ms).elim
    (fun sn => on.1 _ sn _ rr) (fun e => e ▸ rr)
  refine ⟨_,emTupleGapSucc ov lv (entry _ rn).2.1,
    (V.mem_succ _ _).mpr (.inl (below _ rn)),fun h hn => ⟨?_,?_⟩⟩
  · intro hs
    apply (V.mem_succ _ _).mpr
    exact ((V.mem_succ _ _).mp hs).imp (lt.2.2 _ _ hn rn) (congrArg (V.app t))
  · intro nh
    have rh : V.mem r h := by
      rcases on.2.2 _ _ hn rn with eq|hr|rh
      · exact (nh ((V.mem_succ _ _).mpr (.inr eq))).elim
      · exact (nh ((V.mem_succ _ _).mpr (.inl hr))).elim
      · exact rh
    exact emTupleGapSucc (entry _ hn).1 (entry _ hn).2.2 (lt.2.2 _ _ rn hn rh)

/-- The comparison pattern is preserved for arbitrary internally finite
increasing tuples of limit ordinals, with no restriction on the number
of coordinates at which they differ. -/
theorem sharp_actual_em_tuple_gap_any
    (ov : V.Ordinal v) (lv : ¬ ∃ z, V.mem z v ∧ v = V.succ z)
    (ord : ∀ z, P z → V.Ordinal z ∧ V.mem z v ∧ ¬ ∃ q, V.mem q z ∧ z = V.succ q)
    (pi : P i) (bi : V.mem b i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W P i n s) (lt : sharpEMFrameLater V W P i n t)
    (xv : V.mem x v) (fresh : ∀ h, V.mem h n → x ≠ V.app s h) :
    ∃ y, V.mem y v ∧ V.mem b y ∧ ∀ h, V.mem h n → y ≠ V.app t h ∧
      (V.mem x (V.app s h) ↔ V.mem y (V.app t h)) ∧
      (V.mem (V.app s h) x ↔ V.mem (V.app t h) y) := by
  obtain ⟨m,ms,src⟩ := emTupleGapCut ov (ord_mem V.omega_ord nw) ls
    (fun _ hn => (ord _ (ls.2.1 _ hn).1).2.1) xv fresh
  obtain ⟨y,yv,by',tgt⟩ := emTupleGapFill ov lv ord pi bi nw lt ms
  have anti {r z} (zv : V.mem z v) (rz : V.mem r z) : ¬ V.mem z r :=
    fun zr => IU16410.not_self V _ ((ord_mem ov zv).1 _ rz _ zr)
  refine ⟨y,yv,by',?_⟩
  intro h hn
  by_cases hm : V.mem h m
  · have sx := (src _ hn).1 hm
    have ty := (tgt _ hn).1 hm
    exact ⟨fun e => IU16410.not_self V _ (e ▸ ty),iff_of_false (anti xv sx) (anti yv ty),
      iff_of_true sx ty⟩
  · have xs := (src _ hn).2 hm
    have yt := (tgt _ hn).2 hm
    exact ⟨fun e => IU16410.not_self V _ (e ▸ yt),iff_of_true xs yt,
      iff_of_false (anti (ord _ (ls.2.1 _ hn).1).2.1 xs) (anti (ord _ (lt.2.1 _ hn).1).2.1 yt)⟩

theorem sharp_actual_em_tuple_gap
    (ov : V.Ordinal v) (lv : ¬ ∃ z, V.mem z v ∧ v = V.succ z)
    (ord : ∀ z, P z → V.Ordinal z ∧ V.mem z v ∧ ¬ ∃ q, V.mem q z ∧ z = V.succ q)
    (pi : P i) (bi : V.mem b i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W P i n s) (lt : sharpEMFrameLater V W P i n t)
    (kn : V.mem k n) (diff : V.app s k ≠ V.app t k)
    (same : ∀ h, V.mem h n → h ≠ k → V.app s h = V.app t h)
    (xv : V.mem x v) (xi : ¬ V.mem x i) (fresh : ∀ h, V.mem h n → x ≠ V.app s h) :
    ∃ y, V.mem y v ∧ V.mem b y ∧ ∀ h, V.mem h n → y ≠ V.app t h ∧
      (V.mem x (V.app s h) ↔ V.mem y (V.app t h)) ∧
      (V.mem (V.app s h) x ↔ V.mem (V.app t h) y) := by
  -- Keep the original trial when both comparisons at the changed slot agree.
  by_cases keep : (V.mem x (V.app s k) ↔ V.mem x (V.app t k)) ∧
      (V.mem (V.app s k) x ↔ V.mem (V.app t k) x)
  · have bx : V.mem b x := by
      rcases ov.2.2 _ _ (ord _ pi).2.1 xv with e|ix|hx
      · exact e ▸ bi
      · exact (ord_mem ov xv).1 _ ix _ bi
      · exact (xi hx).elim
    refine ⟨x,xv,bx,?_⟩
    intro h hn
    by_cases eq : h = k
    · subst h
      refine ⟨?_,keep⟩
      intro e
      rcases ov.2.2 _ _ (ord _ (ls.2.1 _ kn).1).2.1 (ord _ (lt.2.1 _ kn).1).2.1 with st|st|ts
      · exact diff st
      · exact IU16410.not_self V _ (e ▸ keep.2.mp (e.symm ▸ st))
      · exact IU16410.not_self V _ (e ▸ keep.1.mp (e.symm ▸ ts))
    · rw [← same _ hn eq]
      exact ⟨fresh h hn,Iff.rfl,Iff.rfl⟩
  · exact sharp_actual_em_tuple_gap_any ov lv ord pi bi nw ls lt xv fresh

end IU13B2.Dyadic.InternalTree.Loom
