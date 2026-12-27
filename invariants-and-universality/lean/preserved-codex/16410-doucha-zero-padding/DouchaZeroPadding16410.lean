import DouchaFactorCompression16410

/-! Slutsky zero-label padding on an existing same-model base-return
interval. Zero labels are separate from the two factor colours, and
from rational edge budgets. All rows are unchanged original rows. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private theorem below_cut {b n x : M.obj} (hn : M.mem n M.omega)
    (hb : M.mem b (M.succ n)) (hx : M.mem x b) : M.mem x n := by
  rcases (M.mem_succ _ _).mp hb with h|h
  · exact M.omega_ord.2.1 _ hn _ h _ hx
  · exact h ▸ hx

private theorem succ_le {a b : M.obj} (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (ab : M.mem a b) : M.succ a = b ∨ M.mem (M.succ a) b := by
  rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 _ ha) hb with e|h|h
  · exact .inl e
  · exact .inr h
  · rcases (M.mem_succ _ _).mp h with r|r
    · exact (not_self M b (M.omega_ord.2.1 _ hb _ ab _ r)).elim
    · exact (not_self M b (r.symm ▸ ab)).elim

private theorem zero_or_lt {x : M.obj} (hx : M.mem x M.omega) :
    M.empty = x ∨ M.mem M.empty x := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hx with e|h|h
  · exact .inl e
  · exact .inr h
  · exact (M.laws.empty_spec _ h).elim

private theorem flag_outside {flags n t : M.obj} (F : M.Map flags n M.two) (ht : M.mem t n) :
    OutsideAt M flags (M.singleton M.empty) t ↔ M.app flags t ≠ M.empty := by
  rw [outside_at_read F ht]
  unfold Sets.singleton
  rw [M.laws.pair_spec]
  exact ⟨fun h e => h (.inl e),fun h e => h (e.elim id id)⟩

/-- Padding boundaries computed from the actual zero indicator
graph; neither adjacent run nor its maximality is supplied. -/
structure ZeroBracket (M : ZFCModel.{0}) (flags n first last a b : M.obj) : Prop where
  leftLe : a = first ∨ M.mem a first
  rightLe : M.succ last = b ∨ M.mem (M.succ last) b
  leftBound : M.mem a (M.succ n)
  rightBound : M.mem b (M.succ n)
  leftZeros : ∀ t, M.mem t first → ¬M.mem t a → M.app flags t = M.empty
  rightZeros : ∀ t, M.mem t b → ¬M.mem t (M.succ last) → M.app flags t = M.empty
  leftNeighbor : a = M.empty ∨ ∃ t, M.mem t n ∧ a = M.succ t ∧ M.app flags t ≠ M.empty
  rightNeighbor : b = n ∨ (M.mem b n ∧ M.app flags b ≠ M.empty)

/-- Select the greatest preceding nonzero and least following nonzero
in the original flags, using internal separation and finite order. -/
theorem maximal_zero_bracket {flags n first last : M.obj}
    (hn : M.mem n M.omega) (F : M.Map flags n M.two)
    (hf : M.mem first n) (hl : M.mem last n) :
    ∃ a b, ZeroBracket M flags n first last a b := by
  classical
  have fω := M.omega_ord.1 _ hn _ hf
  have lω := M.omega_ord.1 _ hn _ hl
  have fr := (M.mem_succ _ _).mpr (.inl hf)
  have left : ∃ a, (a = first ∨ M.mem a first) ∧ M.mem a (M.succ n) ∧
      (∀ t, M.mem t first → ¬M.mem t a → M.app flags t = M.empty) ∧
      (a = M.empty ∨ ∃ t, M.mem t n ∧ a = M.succ t ∧ M.app flags t ≠ M.empty) := by
    by_cases h : ∃ t, M.mem t first ∧ OutsideAt M flags (M.singleton M.empty) t
    · obtain ⟨t,H⟩ := latest_exterior_before hn F fr h
      have tn := M.omega_ord.2.1 _ hn _ hf _ H.1
      have tω := M.omega_ord.1 _ hn _ tn
      have p := succ_le tω fω H.1
      have nbound : M.mem (M.succ t) n := p.elim (fun e => e.symm ▸ hf)
        (fun r => M.omega_ord.2.1 _ hn _ hf _ r)
      refine ⟨M.succ t,p,(M.mem_succ _ _).mpr (.inl nbound),?_,
        .inr ⟨t,tn,rfl,(flag_outside F tn).mp H.2.1⟩⟩
      intro j jf notEarlier
      have jn := M.omega_ord.2.1 _ hn _ hf _ jf
      have jω := M.omega_ord.1 _ hn _ jn
      have tj : M.mem t j := by
        rcases M.omega_ord.2.2 _ _ tω jω with e|h|h
        · exact (notEarlier ((M.mem_succ _ _).mpr (.inr e.symm))).elim
        · exact h
        · exact (notEarlier ((M.mem_succ _ _).mpr (.inl h))).elim
      exact Classical.byContradiction fun failure => H.2.2 j jf tj ((flag_outside F jn).mpr failure)
    · have p := zero_or_lt fω
      have nz := p.elim (fun e => e.symm ▸ hf) (fun h => M.omega_ord.2.1 _ hn _ hf _ h)
      exact ⟨M.empty,p,(M.mem_succ _ _).mpr (.inl nz),fun t tf _ =>
        Classical.byContradiction fun e => h ⟨t,tf,(flag_outside F (M.omega_ord.2.1 _ hn _ hf _ tf)).mpr e⟩,
        .inl rfl⟩
  obtain ⟨a,af,asN,az,prev⟩ := left
  obtain ⟨D,DR⟩ := M.cut n (push (M.succ last) (push flags (M.env (M.singleton M.empty))))
    (fun s => ¬M.mem (s 0) (s 1) ∧ OutsideAt M (s 2) (s 3) (s 0))
    ((D.atom M 0 1).neg.both (dOutsideAt M 2 3 0))
  change ∀ t, M.mem t D ↔ M.mem t n ∧ ¬M.mem t (M.succ last) ∧ OutsideAt M flags (M.singleton M.empty) t at DR
  by_cases h : ∃ t, M.mem t D
  · obtain ⟨q,hq⟩ := h
    obtain ⟨b,hb,min⟩ := M.laws.foundation D (nonempty_set hq)
    obtain ⟨bn,bAfter,out⟩ := (DR b).mp hb
    have bω := M.omega_ord.1 _ hn _ bn
    have old : M.succ last = b ∨ M.mem (M.succ last) b := by
      rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 _ lω) bω with e|l|r
      · exact .inl e
      · exact .inr l
      · exact (bAfter r).elim
    exact ⟨a,b,af,old,asN,(M.mem_succ _ _).mpr (.inl bn),az,fun t tb tl =>
      Classical.byContradiction (fun e =>
        have tn := M.omega_ord.2.1 _ hn _ bn _ tb
        min t tb ((DR t).mpr ⟨tn,tl,(flag_outside F tn).mpr e⟩)),prev,.inr ⟨bn,(flag_outside F bn).mp out⟩⟩
  · exact ⟨a,n,af,succ_le lω hn hl,asN,(M.mem_succ _ _).mpr (.inr rfl),az,
      fun t tn tl => Classical.byContradiction (fun e => h ⟨t,(DR t).mpr ⟨tn,tl,(flag_outside F tn).mpr e⟩⟩),
      prev,.inl rfl⟩

/-- Consume the supplied exact interval, rather than replacing its graph
or assuming a new scan readback. -/
private theorem exact_window_multiplier (U : GroupCode M) {w n p a b k off cut scan : M.obj}
    (hn : M.mem n M.omega) (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (ab : a = b ∨ M.mem a b) (bn : M.mem b (M.succ n))
    (W : M.Map w n U.carrier) (P : WordScan U w n p)
    (I : WordInterval M U.carrier w a b k off cut) (S : WordScan U cut k scan) :
    U.prod (M.app p a) (M.app scan k) = M.app p b := by
  obtain ⟨h,H,hr⟩ := restrict_map W (fun _ ib => below_cut hn bn ib)
  have asub : M.sub a b := ab.elim (fun e _ x => e ▸ x) (M.omega_ord.2.1 _ hb _)
  obtain ⟨l,L,lr⟩ := restrict_map H asub
  have join : JoinedMap M U.carrier a k off l cut h := by
    refine ⟨I.bound.symm ▸ H,fun i hi => (lr i hi).symm,fun i hi => ?_⟩
    obtain ⟨lo,_,r⟩ := I.forward i hi
    exact (hr _ lo).trans r.symm
  have aN : M.mem a (M.succ n) := ab.elim (fun e => e.symm ▸ bn)
    (fun e => (M.mem_succ _ _).mpr (.inl (below_cut hn bn e)))
  obtain ⟨q,Q⟩ := word_scan_exists U ha L
  have aa : M.mem a (M.succ a) := (M.mem_succ _ _).mpr (.inr rfl)
  have kk : M.mem k (M.succ k) := (M.mem_succ _ _).mpr (.inr rfl)
  have aEq := scan_agree U hn ha P Q (fun i _ hi =>
    ((lr i hi).trans (hr i (asub i hi))).symm) a aN aa
  have v : WordValue U l a (M.app p a) := ⟨q,Q,aEq.symm ▸ (Q.map.2 _ aa).2⟩
  have v' : WordValue U cut k (M.app scan k) := ⟨scan,S,(S.map.2 _ kk).2⟩
  obtain ⟨t,T,tr⟩ := I.bound ▸ joined_word_value U ha I.length I.shift join v v'
  have bb : M.mem b (M.succ b) := (M.mem_succ _ _).mpr (.inr rfl)
  exact ((scan_agree U hn hb P T (fun i _ hi => (hr i hi).symm) _ bn bb).trans
    (map_at T.map tr)).symm

private theorem left_cancel (U : GroupCode M) {a x y : M.obj}
    (aU : M.mem a U.carrier) (xU : M.mem x U.carrier) (yU : M.mem y U.carrier)
    (eq : U.prod a x = U.prod a y) : x = y := by
  have step (z) (zU : M.mem z U.carrier) : U.prod (U.inverse a) (U.prod a z) = z := by
    have inv : U.prod (U.inverse a) a = U.id := (U.inv_law _ aU).1
    exact (U.assoc _ _ _ (inverse_mem U aU) aU zU).symm.trans
      ((congrArg (fun t => U.prod t z) inv).trans (U.unit_law _ zU).1)
  exact (step x xU).symm.trans ((congrArg (U.prod (U.inverse a)) eq).trans (step y yU))

/-- Maximal zero-label padding of one genuine base-return window.
The padded interval remains in the same factor, has base product,
and has the precise two endpoint and two outside-neighbor tests. -/
theorem zero_pad_base_return {A C E f n w p flags first last k off cut scan : M.obj}
    (Base : SignedGroupChart M A) (Factor : SignedGroupChart M C) (U : SignedGroupChart M E)
    (ac : M.sub A C) (ce : M.sub C E)
    (emb : Embedding Base.group U.group f)
    (literal : ∀ x, M.mem x Base.group.carrier → M.app f x = x)
    (hn : M.mem n M.omega) (hf : M.mem first n) (hl : M.mem last n)
    (fl : M.mem first (M.succ last)) (W : M.Map w n U.group.carrier) (P : WordScan U.group w n p)
    (F : M.Map flags n M.two)
    (zeroIsBase : ∀ t, M.mem t n → M.app flags t = M.empty → M.mem (M.app w t) Base.group.carrier)
    (outsideFirst : OutsideAt M w Base.group.carrier first)
    (outsideLast : OutsideAt M w Base.group.carrier last)
    (I : WordInterval M U.group.carrier w first (M.succ last) k off cut)
    (S : WordScan U.group cut k scan) (coreFactor : M.Map cut k Factor.group.carrier)
    (coreBase : M.mem (M.app scan k) Base.group.carrier) :
    ∃ a b j shift padded val e, ZeroBracket M flags n first last a b ∧ b = M.succ e ∧
      (M.mem (M.app w a) Base.group.carrier → M.app flags a = M.empty) ∧
      (M.mem (M.app w e) Base.group.carrier → M.app flags e = M.empty) ∧
      WordInterval M U.group.carrier w a b j shift padded ∧ WordScan U.group padded j val ∧
      M.Map padded j Factor.group.carrier ∧ M.mem (M.app val j) Base.group.carrier := by
  classical
  obtain ⟨a,b,H⟩ := maximal_zero_bracket hn F hf hl
  have fω := M.omega_ord.1 _ hn _ hf
  have lω := M.omega_ord.1 _ hn _ hl
  have sω := M.laws.infinity.1.2 _ lω
  have nS := succ_le lω hn hl
  have coreBound : M.mem (M.succ last) (M.succ n) := (M.mem_succ _ _).mpr (nS.elim Or.inr Or.inl)
  have aω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ H.leftBound
  have bω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ H.rightBound
  have fb : M.mem first b := H.rightLe.elim (fun e => e ▸ fl) (fun lt =>
    M.omega_ord.2.1 _ bω _ lt _ fl)
  have ab : M.mem a b := H.leftLe.elim (fun e => e.symm ▸ fb) (fun lt =>
    M.omega_ord.2.1 _ bω _ fb _ lt)
  have bNonzero := nonempty_set ab
  obtain ⟨e,eω,bEq⟩ := (M.pred b bω).resolve_left bNonzero
  have eb : M.mem e b := bEq.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
  have coreMultiplier := exact_window_multiplier U.group hn fω sω (.inr fl) coreBound W P I S
  have leftEnd : M.mem (M.app w a) Base.group.carrier → M.app flags a = M.empty := by
    intro base
    rcases H.leftLe with eq|lt
    · exact (((outside_at_read W hf).mp outsideFirst) (eq ▸ base)).elim
    · exact H.leftZeros _ lt (not_self M a)
  have lateOrEq : e = last ∨ ¬M.mem e (M.succ last) := by
    classical
    by_cases before : M.mem e (M.succ last)
    · rcases (M.mem_succ _ _).mp before with lt|eq
      · have lB : M.mem last b := H.rightLe.elim
          (fun q => q ▸ (M.mem_succ _ _).mpr (.inr rfl))
          (fun q => M.omega_ord.2.1 _ bω _ q _ ((M.mem_succ _ _).mpr (.inr rfl)))
        rw [bEq] at lB
        rcases (M.mem_succ _ _).mp lB with h|h
        · exact (not_self M e (M.omega_ord.2.1 _ eω _ h _ lt)).elim
        · exact (not_self M _ (h ▸ lt)).elim
      · exact .inl eq
    · exact .inr before
  have rightEnd : M.mem (M.app w e) Base.group.carrier → M.app flags e = M.empty := by
    intro base
    rcases lateOrEq with eq|later
    · exact (((outside_at_read W hl).mp outsideLast) (eq ▸ base)).elim
    · exact H.rightZeros e eb later
  have leftZero (t) (ht : M.mem t first) (ta : ¬ M.mem t a) :
      M.mem (M.app w t) Base.group.carrier :=
    zeroIsBase _ (M.omega_ord.2.1 _ hn _ hf _ ht) (H.leftZeros _ ht ta)
  have rightZero (t) (ht : M.mem t b) (ta : ¬ M.mem t (M.succ last)) :
      M.mem (M.app w t) Base.group.carrier :=
    zeroIsBase _ (below_cut hn H.rightBound ht) (H.rightZeros _ ht ta)
  have localRow (t) (tb : M.mem t b) (ta : ¬M.mem t a) :
      M.mem (M.app w t) Factor.group.carrier ∨
        ∃ x, M.mem x Base.group.carrier ∧ M.atPair f x (M.app w t) := by
    have pack (base : M.mem (M.app w t) Base.group.carrier) :
        ∃ x, M.mem x Base.group.carrier ∧ M.atPair f x (M.app w t) := by
      have h := (emb.1.1.2 _ base).2
      rw [literal _ base] at h
      exact ⟨_,base,h⟩
    by_cases before : M.mem t first
    · exact .inr (pack (leftZero t before ta))
    · by_cases after : M.mem t (M.succ last)
      · obtain ⟨r,ri,_,read⟩ := I.backward t after before
        exact .inl (read ▸ (coreFactor.2 r ri).1)
      · exact .inr (pack (rightZero t tb after))
  have ae : M.sub A E := fun x hx => ce x (ac x hx)
  obtain ⟨i,_,_,ls,_,LS,_,lBase,lEq⟩ := signed_factor_window_product Base Base U (fun _ h => h) ae
    emb literal hn aω fω H.leftLe (.inr hf) W P (fun t h e => .inl (leftZero t h e))
  obtain ⟨j,_,_,rs,_,RS,_,rBase,rEq⟩ := signed_factor_window_product Base Base U (fun _ h => h) ae
    emb literal hn sω bω H.rightLe (((M.mem_succ _ _).mp H.rightBound).elim Or.inr Or.inl) W P
    (fun t h e => .inl (rightZero t h e))
  obtain ⟨m,g,ww,ps,win,PS,wordF,_,padEq⟩ := signed_factor_window_product Base Factor U ac ce emb literal
    hn aω bω (.inr ab) (((M.mem_succ _ _).mp H.rightBound).elim Or.inr Or.inl) W P localRow
  let l := M.app ls i
  let x := M.app scan k
  let r := M.app rs j
  have lU := (LS.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
  have xU := (S.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
  have rU := (RS.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
  have aU := (P.map.2 _ H.leftBound).1
  have paddedU := (PS.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
  have eq : U.group.prod (M.app p a) (M.app ps m) =
      U.group.prod (M.app p a) (U.group.prod (U.group.prod l x) r) := by
    calc
      _ = M.app p b := padEq
      _ = U.group.prod (M.app p (M.succ last)) r := rEq.symm
      _ = U.group.prod (U.group.prod (M.app p first) x) r :=
        congrArg (fun t => U.group.prod t r) coreMultiplier.symm
      _ = U.group.prod (U.group.prod (U.group.prod (M.app p a) l) x) r :=
        congrArg (fun t => U.group.prod (U.group.prod t x) r) lEq.symm
      _ = _ := (congrArg (fun t => U.group.prod t r) (U.group.assoc _ _ _ aU lU xU)).trans
        (U.group.assoc _ _ _ aU (product_mem U.group lU xU) rU)
  have exactProd := left_cancel U.group aU paddedU (product_mem U.group (product_mem U.group lU xU) rU) eq
  have prod (a b) (ha : M.mem a Base.group.carrier) (hb : M.mem b Base.group.carrier) :
      Base.group.prod a b = U.group.prod a b := by
    have h := emb.1.2.2 _ _ ha hb
    rwa [literal _ (product_mem Base.group ha hb),literal _ ha,literal _ hb] at h
  have base := product_mem Base.group (product_mem Base.group lBase coreBase) rBase
  rw [prod _ _ (product_mem Base.group lBase coreBase) rBase,prod _ _ lBase coreBase,← exactProd] at base
  exact ⟨a,b,m,g,ww,ps,e,H,bEq,leftEnd,rightEnd,win,PS,wordF,base⟩

end IU16410.DouchaMixed
