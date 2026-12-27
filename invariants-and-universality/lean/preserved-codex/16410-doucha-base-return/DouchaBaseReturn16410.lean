import DouchaFactorCompression16410
import DouchaAlternatingProduct16410

/-! Contiguous return to the common base for the actual signed-word
factors. The original internal word, labels, cuts and products remain
literal; no evaluation tree or metric bound is inferred. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 10000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private theorem below_cut {b n x : M.obj} (hn : M.mem n M.omega)
    (hb : M.mem b (M.succ n)) (hx : M.mem x b) : M.mem x n := by
  rcases (M.mem_succ _ _).mp hb with h|h
  · exact M.omega_ord.2.1 _ hn _ h _ hx
  · exact h ▸ hx

private theorem le_of_not_reverse {a b : M.obj} (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (no : ¬M.mem b a) : a = b ∨ M.mem a b := by
  rcases M.omega_ord.2.2 _ _ ha hb with e|h|h
  · exact .inl e
  · exact .inr h
  · exact (no h).elim

private theorem succ_le {a b : M.obj} (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (ab : M.mem a b) : M.succ a = b ∨ M.mem (M.succ a) b := by
  apply le_of_not_reverse (M.laws.infinity.1.2 _ ha) hb
  intro e
  rcases (M.mem_succ _ _).mp e with r|r
  · exact not_self M b (M.omega_ord.2.1 _ hb _ ab _ r)
  · exact not_self M b (r.symm ▸ ab)

private theorem final_of_scan_unique (U : GroupCode M) {k w p z : M.obj}
    (hk : M.mem k M.omega) (P : WordScan U w k p) (Z : WordValue U w k z) :
    M.app p k = z := by
  obtain ⟨q,Q,zr⟩ := Z
  have bound : M.mem k (M.succ k) := (M.mem_succ _ _).mpr (.inr rfl)
  exact (scan_agree U hk hk P Q (fun _ _ _ => rfl) _ bound bound).trans (map_at Q.map zr)

private theorem ambient_cancel_left (U : GroupCode M) {a x y : M.obj}
    (ha : M.mem a U.carrier) (hx : M.mem x U.carrier) (hy : M.mem y U.carrier)
    (eq : U.prod a x = U.prod a y) : x = y := by
  have eq' (t) (ht : M.mem t U.carrier) : U.prod (U.inverse a) (U.prod a t) = t := by
    have inv : U.prod (U.inverse a) a = U.id := (U.inv_law _ ha).1
    exact (U.assoc _ _ _ (inverse_mem U ha) ha ht).symm.trans
      ((congrArg (fun q => U.prod q t) inv).trans (U.unit_law _ ht).1)
  exact (eq' x hx).symm.trans ((congrArg (U.prod (U.inverse a)) eq).trans (eq' y hy))

/-- Trim base elements from both sides using the actual base embedding,
not an assumed transport of inverse or multiplication. -/
private theorem base_middle {Base U : GroupCode M} {f l x r z : M.obj}
    (emb : Embedding Base U f)
    (literal : ∀ b, M.mem b Base.carrier → M.app f b = b)
    (hl : M.mem l Base.carrier) (hr : M.mem r Base.carrier) (hz : M.mem z Base.carrier)
    (hx : M.mem x U.carrier) (sum : z = U.prod (U.prod l x) r) :
    M.mem x Base.carrier := by
  have inc (b) (h : M.mem b Base.carrier) : M.mem b U.carrier :=
    literal b h ▸ (emb.1.1.2 _ h).1
  have prod (b c) (hb : M.mem b Base.carrier) (hc : M.mem c Base.carrier) :
      Base.prod b c = U.prod b c := by
    have e := emb.1.2.2 _ _ hb hc
    rwa [literal _ (product_mem Base hb hc),literal _ hb,literal _ hc] at e
  have idEq : Base.id = U.id := (literal _ Base.unit_mem).symm.trans emb.1.2.1
  let li := Base.inverse l
  let ri := Base.inverse r
  have hli := inverse_mem Base hl
  have hri := inverse_mem Base hr
  have liU := inc li hli
  have riU := inc ri hri
  have lU := inc l hl
  have rU := inc r hr
  have lv : U.prod li l = U.id := (prod _ _ hli hl).symm.trans ((Base.inv_law _ hl).1.trans idEq)
  have rv : U.prod r ri = U.id := (prod _ _ hr hri).symm.trans ((Base.inv_law _ hr).2.trans idEq)
  have cutLeft : U.prod li z = U.prod x r := by
    calc
      U.prod li z = U.prod li (U.prod (U.prod l x) r) := congrArg (U.prod li) sum
      _ = U.prod (U.prod li (U.prod l x)) r :=
        (U.assoc _ _ _ liU (product_mem U lU hx) rU).symm
      _ = U.prod (U.prod (U.prod li l) x) r :=
        congrArg (fun t => U.prod t r) (U.assoc _ _ _ liU lU hx).symm
      _ = U.prod x r := (congrArg (fun t => U.prod (U.prod t x) r) lv).trans
        (congrArg (fun t => U.prod t r) (U.unit_law _ hx).1)
  have finish : U.prod (U.prod li z) ri = x :=
    (congrArg (fun t => U.prod t ri) cutLeft).trans
      ((U.assoc _ _ _ hx rU riU).trans ((congrArg (U.prod x) rv).trans (U.unit_law _ hx).2))
  have inside := product_mem Base (product_mem Base hli hz) hri
  rw [prod _ _ (product_mem Base hli hz) hri,prod _ _ hli hz,finish] at inside
  exact inside

/-- True first/last exterior positions of a same-colour band, cut out as
the original contiguous subword. Its product is in the common base. -/
private theorem trim_base_band {A C E f n w tags scan a b first last z : M.obj}
    (Base : SignedGroupChart M A) (Factor : SignedGroupChart M C) (U : SignedGroupChart M E)
    (ac : M.sub A C) (ce : M.sub C E) (emb : Embedding Base.group U.group f)
    (literal : ∀ x, M.mem x Base.group.carrier → M.app f x = x)
    (hn : M.mem n M.omega) (ab : M.mem a b) (bb : M.mem b (M.succ n))
    (W : M.Map w n U.group.carrier) (P : WordScan U.group w n scan)
    (band : ExteriorBand M w tags Base.group.carrier a b first last)
    (localFactor : ∀ t, M.mem t b → ¬M.mem t a → OutsideAt M w Base.group.carrier t →
      M.mem (M.app w t) Factor.group.carrier)
    (zBase : M.mem z Base.group.carrier) (blockProd : U.group.prod (M.app scan a) z = M.app scan b) :
    ∃ k off cut p, M.mem first (M.succ last) ∧ k ≠ M.empty ∧
      WordInterval M U.group.carrier w first (M.succ last) k off cut ∧
      WordScan U.group cut k p ∧ M.Map cut k Factor.group.carrier ∧
      M.mem (M.app p k) Base.group.carrier := by
  classical
  have ae := below_cut hn bb ab
  have aω := M.omega_ord.1 _ hn _ ae
  have bω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ bb
  have fn := below_cut hn bb band.firstIn.1
  have fω := M.omega_ord.1 _ hn _ fn
  have ln := below_cut hn bb band.lastIn.1
  have lω := M.omega_ord.1 _ hn _ ln
  have lsω := M.laws.infinity.1.2 _ lω
  have af := le_of_not_reverse aω fω band.firstIn.2.1
  have lsB := succ_le lω bω band.lastIn.1
  have fLs : M.mem first (M.succ last) := by
    have fl := le_of_not_reverse fω lω
      (band.firstLeast last band.lastIn.1 band.lastIn.2.1 band.lastIn.2.2)
    exact (M.mem_succ _ _).mpr (fl.elim Or.inr Or.inl)
  have lsN := succ_le lω hn ln
  have aeN : M.mem a (M.succ n) := (M.mem_succ _ _).mpr (.inl ae)
  have firstMargin (t) (tf : M.mem t first) (ta : ¬M.mem t a) :
      M.mem (M.app w t) Base.group.carrier := by
    have tb := M.omega_ord.2.1 _ bω _ band.firstIn.1 _ tf
    have tn := below_cut hn bb tb
    exact Classical.byContradiction (fun h => band.firstLeast t tb ta ((outside_at_read W tn).mpr h) tf)
  have lastMargin (t) (tb : M.mem t b) (tNot : ¬M.mem t (M.succ last)) :
      M.mem (M.app w t) Base.group.carrier := by
    have tn := below_cut hn bb tb
    have tω := M.omega_ord.1 _ hn _ tn
    have lt : M.mem last t := by
      rcases M.omega_ord.2.2 _ _ lω tω with e|h|h
      · exact (tNot ((M.mem_succ _ _).mpr (.inr e.symm))).elim
      · exact h
      · exact (tNot ((M.mem_succ _ _).mpr (.inl h))).elim
    exact Classical.byContradiction (fun h => band.lastGreatest t tb lt ((outside_at_read W tn).mpr h))
  have coreLocal (t) (tl : M.mem t (M.succ last)) (outsideF : ¬M.mem t first) :
      M.mem (M.app w t) Factor.group.carrier ∨
        ∃ x, M.mem x Base.group.carrier ∧ M.atPair f x (M.app w t) := by
    have tb := lsB.elim (fun e => e ▸ tl) (fun lt => M.omega_ord.2.1 _ bω _ lt _ tl)
    have tn := below_cut hn bb tb
    have ta : ¬M.mem t a := fun h =>
      outsideF (af.elim (fun e => e ▸ h) (fun lt => M.omega_ord.2.1 _ fω _ lt _ h))
    by_cases base : M.mem (M.app w t) Base.group.carrier
    · have e := (emb.1.1.2 _ base).2
      rw [literal _ base] at e
      exact .inr ⟨_,base,e⟩
    · exact .inl (localFactor t tb ta ((outside_at_read W tn).mpr base))
  have aeU : M.sub A E := fun x hx => ce x (ac x hx)
  obtain ⟨kl,_,_,pl,_,PL,_,leftB,leftEq⟩ :=
    signed_factor_window_product Base Base U (fun _ h => h) aeU emb literal
      hn aω fω af (.inr fn) W P (fun t h j => .inl (firstMargin t h j))
  obtain ⟨kr,_,_,pr,_,PR,_,rightB,rightEq⟩ :=
    signed_factor_window_product Base Base U (fun _ h => h) aeU emb literal
      hn lsω bω lsB (((M.mem_succ _ _).mp bb).elim Or.inr Or.inl) W P
      (fun t h j => .inl (lastMargin t h j))
  obtain ⟨k,off,cut,p,Window,Core,FactorMap,_,coreEq⟩ :=
    signed_factor_window_product Base Factor U ac ce emb literal hn fω lsω (.inr fLs) lsN W P coreLocal
  let l := M.app pl kl
  let r := M.app pr kr
  let x := M.app p k
  have lU := (PL.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
  have rU := (PR.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
  have xU := (Core.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
  have aU := (P.map.2 _ aeN).1
  have zU := literal _ zBase ▸ (emb.1.1.2 _ zBase).1
  have outer : U.group.prod (M.app scan a) z =
      U.group.prod (M.app scan a) (U.group.prod (U.group.prod l x) r) := by
    calc
      _ = M.app scan b := blockProd
      _ = U.group.prod (M.app scan (M.succ last)) r := rightEq.symm
      _ = U.group.prod (U.group.prod (M.app scan first) x) r :=
        congrArg (fun t => U.group.prod t r) coreEq.symm
      _ = U.group.prod (U.group.prod (U.group.prod (M.app scan a) l) x) r :=
        congrArg (fun t => U.group.prod (U.group.prod t x) r) leftEq.symm
      _ = U.group.prod (M.app scan a) (U.group.prod (U.group.prod l x) r) :=
        (congrArg (fun t => U.group.prod t r) (U.group.assoc _ _ _ aU lU xU)).trans
          (U.group.assoc _ _ _ aU (product_mem U.group lU xU) rU)
  have zEq := ambient_cancel_left U.group aU zU
    (product_mem U.group (product_mem U.group lU xU) rU) outer
  have nonempty : k ≠ M.empty := by
    intro h
    have eq := Window.bound.symm.trans ((congrArg (M.app off) h).trans Window.shift.start)
    exact not_self M first (eq ▸ fLs)
  exact ⟨k,off,cut,p,fLs,nonempty,Window,Core,FactorMap,base_middle emb literal leftB rightB zBase xU zEq⟩

/-- A list with real exterior input whose whole product lies in the
base has a genuine contiguous one-factor return to the base, with
exterior endpoints in the unchanged original word. -/
theorem signed_contiguous_base_return {A C D E n w tags scan : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ac : M.sub A C) (ad : M.sub A D) (ce : M.sub C E) (de : M.sub D E)
    (exactBase : ∀ x, M.mem x C → M.mem x D → M.mem x A)
    (hn : M.mem n M.omega)
    (I : TaggedFactorWord M Left.group.carrier Right.group.carrier U.group.carrier n w tags)
    (P : WordScan U.group w n scan)
    (hasOut : ∃ t, M.mem t n ∧ OutsideAt M w Base.group.carrier t)
    (inBase : M.mem (M.app scan n) Base.group.carrier) :
    ∃ first last k off cut p, M.mem first n ∧ M.mem last n ∧
      M.mem first (M.succ last) ∧ k ≠ M.empty ∧
      OutsideAt M w Base.group.carrier first ∧ OutsideAt M w Base.group.carrier last ∧
      WordInterval M U.group.carrier w first (M.succ last) k off cut ∧ WordScan U.group cut k p ∧
      ((M.app tags first = M.empty ∧ M.Map cut k Left.group.carrier) ∨
       (M.app tags first = M.one ∧ M.Map cut k Right.group.carrier)) ∧
      M.mem (M.app p k) Base.group.carrier := by
  classical
  have ae : M.sub A E := fun x hx => ce x (ac x hx)
  obtain ⟨f,emb,lit⟩ := signed_chart_inclusion Base U ae
  obtain ⟨k,T,g,small,col,res,Q⟩ := canonical_factor_compression Base Left Right U ac ad ce de hn I P hasOut
  have oneBase : ∃ j, M.mem j k ∧ M.mem (M.app small j) Base.group.carrier := by
    apply Classical.byContradiction
    intro no
    have J : AlternatingInput M Base.group.carrier Left.group.carrier Right.group.carrier
        U.group.carrier f k small col := by
      refine ⟨Q.wordMap,Q.tagMap,Q.factorRows,Q.tagsAlternate,?_⟩
      rintro j hj ⟨x,hx,entry⟩
      exact no ⟨j,hj,((lit _ hx).symm.trans (map_at emb.1.1 entry)) ▸ hx⟩
    obtain ⟨out,Val,_,notBase⟩ := alternating_product_outside_base Base Left Right U ae ce de exactBase
      emb lit Q.cutRoster.length Q.lengthNonzero J
    have endEq := (final_of_scan_unique U.group Q.cutRoster.length Q.compressedScan Val).symm.trans Q.preserves
    have hit := (emb.1.1.2 _ inBase).2
    rw [lit _ inBase,← endEq] at hit
    exact notBase ⟨_,endEq.symm ▸ inBase,hit⟩
  obtain ⟨j,jk,blockBase⟩ := oneBase
  obtain ⟨first,last,Band,tag,prod⟩ := Q.endpoints j jk
  obtain ⟨_,bT,ab,_⟩ := adjacent_block_cuts Q.cutRoster jk
  have bb := ((Q.cutRoster.exactSet _).mp bT).1
  have fn := below_cut hn bb Band.firstIn.1
  have ln := below_cut hn bb Band.lastIn.1
  rcases Q.factorRows j jk with ⟨zero,_⟩|⟨one,_⟩
  · have localTerms (t) (tb : M.mem t (M.app g (M.succ j))) (ta : ¬M.mem t (M.app g j))
        (out : OutsideAt M w Base.group.carrier t) : M.mem (M.app w t) Left.group.carrier := by
      have tc := (Band.colour t tb ta out).trans (tag.trans zero)
      rcases I.factor t (below_cut hn bb tb) with ⟨_,h⟩|⟨e,_⟩
      · exact h
      · exact (M.succ_ne M.empty (e.symm.trans tc)).elim
    obtain ⟨m,off,cut,p,order,nonempty,W,S,LF,base⟩ :=
      trim_base_band Base Left U ac ce emb lit hn ab bb I.words P Band localTerms blockBase prod
    exact ⟨first,last,m,off,cut,p,fn,ln,order,nonempty,Band.firstIn.2.2,Band.lastIn.2.2,W,S,.inl ⟨tag.trans zero,LF⟩,base⟩
  · have localTerms (t) (tb : M.mem t (M.app g (M.succ j))) (ta : ¬M.mem t (M.app g j))
        (out : OutsideAt M w Base.group.carrier t) : M.mem (M.app w t) Right.group.carrier := by
      have tc := (Band.colour t tb ta out).trans (tag.trans one)
      rcases I.factor t (below_cut hn bb tb) with ⟨e,_⟩|⟨_,h⟩
      · exact (M.succ_ne M.empty (tc.symm.trans e)).elim
      · exact h
    obtain ⟨m,off,cut,p,order,nonempty,W,S,RF,base⟩ :=
      trim_base_band Base Right U ad de emb lit hn ab bb I.words P Band localTerms blockBase prod
    exact ⟨first,last,m,off,cut,p,fn,ln,order,nonempty,Band.firstIn.2.2,Band.lastIn.2.2,W,S,.inr ⟨tag.trans one,RF⟩,base⟩

/-- The identity version on the exact same checked ambient group. -/
theorem signed_contiguous_return_from_identity {A C D E n w tags scan : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ac : M.sub A C) (ad : M.sub A D) (ce : M.sub C E) (de : M.sub D E)
    (exactBase : ∀ x, M.mem x C → M.mem x D → M.mem x A)
    (hn : M.mem n M.omega)
    (I : TaggedFactorWord M Left.group.carrier Right.group.carrier U.group.carrier n w tags)
    (P : WordScan U.group w n scan)
    (hasOut : ∃ t, M.mem t n ∧ OutsideAt M w Base.group.carrier t)
    (identity : M.app scan n = U.group.id) :
    ∃ first last k off cut p, M.mem first n ∧ M.mem last n ∧
      M.mem first (M.succ last) ∧ k ≠ M.empty ∧
      OutsideAt M w Base.group.carrier first ∧ OutsideAt M w Base.group.carrier last ∧
      WordInterval M U.group.carrier w first (M.succ last) k off cut ∧ WordScan U.group cut k p ∧
      ((M.app tags first = M.empty ∧ M.Map cut k Left.group.carrier) ∨
       (M.app tags first = M.one ∧ M.Map cut k Right.group.carrier)) ∧
      M.mem (M.app p k) Base.group.carrier := by
  have eq : M.app scan n = Base.group.id := identity.trans (U.identity.trans Base.identity.symm)
  exact signed_contiguous_base_return Base Left Right U ac ad ce de exactBase hn I P
    hasOut (eq.symm ▸ Base.group.unit_mem)

end IU16410.DouchaMixed
