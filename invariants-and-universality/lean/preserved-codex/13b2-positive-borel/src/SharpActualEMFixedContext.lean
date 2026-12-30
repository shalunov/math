import SharpActualEMNegativeStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop}
  {B i j n k s t z x y X U O C E S F D δ r q T L : V.obj}

/-- Replace exactly the slot k, keeping the prescribed surrounding tuple. -/
def sharpEMReplaces (V : ZFCModel.{0}) (U n k s x t : V.obj) : Prop :=
  V.Map t n U ∧ V.app t k = x ∧ ∀ h, V.mem h n → h ≠ k → V.app t h = V.app s h

theorem sharpEMReplaces.unique (a : sharpEMReplaces V U n k s x t)
    (b : sharpEMReplaces V U n k s x z) : t = z := by
  apply V.map_ext a.1 b.1
  intro h hn
  by_cases hk : h = k
  · subst h
    exact a.2.1.trans b.2.1.symm
  exact (a.2.2 _ hn hk).trans (b.2.2 _ hn hk).symm

/-- A substitution lying in the indicated gap preserves the later-tuple
condition. No definability or closure assumption on J is used. -/
theorem sharpEMReplaces.later (a : sharpEMReplaces V U n k s x t)
    (ls : sharpEMFrameLater V U J i n s) (jx : J x) (xi : ¬ V.mem x i)
    (lo : ∀ h, V.mem h n → V.mem h k → V.mem (V.app s h) x)
    (hi : ∀ h, V.mem h n → V.mem k h → V.mem x (V.app s h)) :
    sharpEMFrameLater V U J i n t := by
  refine ⟨a.1,fun h hn => ?_,fun h m hn mn hm => ?_⟩
  · by_cases hk : h = k
    · rw [hk,a.2.1]
      exact ⟨jx,xi⟩
    rw [a.2.2 _ hn hk]
    exact ls.2.1 _ hn
  · by_cases hk : h = k
    · subst h
      have ne : m ≠ k := fun e => IU16410.not_self V k (e ▸ hm)
      rw [a.2.1,a.2.2 _ mn ne]
      exact hi _ mn hm
    rw [a.2.2 _ hn hk]
    by_cases mk : m = k
    · subst m
      rw [a.2.1]
      exact lo _ hn hm
    rw [a.2.2 _ mn mk]
    exact ls.2.2 _ _ hn mn hm

/-- The substitution graph is defined on every entry of the input set X. -/
theorem sharp_actual_em_replace_at (sm : V.Map s n U) (kn : V.mem k n) (xu : V.sub X U) :
    ∃ F D, V.Map F X D ∧ V.InjOn F X ∧
      ∀ x, V.mem x X → sharpEMReplaces V U n k s x (V.app F x) := by
  obtain ⟨D,stock⟩ := V.map_space n U
  obtain ⟨R,rel⟩ := V.relate X D (push k (push n (V.env s))) (fun u =>
    V.atPair (u 1) (u 2) (u 0) ∧
      ∀ h y, V.mem h (u 3) → ¬ h = u 2 → V.atPair (u 4) h y → V.atPair (u 1) h y)
    (by int16410)
  change V.Rel X D R (fun x t => V.atPair t k x ∧
    ∀ h y, V.mem h n → ¬ h = k → V.atPair s h y → V.atPair t h y) at rel
  obtain ⟨F,fm,read⟩ := select rel (fun x xx => by
    obtain ⟨t,tr⟩ := V.relate n U (push k (push x (V.env s))) (fun u =>
      (u 0 = u 2 ∧ u 1 = u 3) ∨ (¬ u 0 = u 2 ∧ V.atPair (u 4) (u 0) (u 1))) (by int16410)
    change V.Rel n U t (fun h y => (h = k ∧ y = x) ∨ (¬ h = k ∧ V.atPair s h y)) at tr
    obtain ⟨tm,_⟩ := tr.map (fun h hn => by
      by_cases hk : h = k
      · exact ⟨x,xu _ xx,.inl ⟨hk,rfl⟩,fun _ _ e =>
          e.elim And.right (fun no => (no.1 hk).elim)⟩
      exact ⟨_,(sm.2 _ hn).1,.inr ⟨hk,(sm.2 _ hn).2⟩,fun _ _ e =>
        e.elim (fun yes => (hk yes.1).elim) (fun no => (map_at sm no.2).symm)⟩)
    exact ⟨_,(stock _).mpr tm,(tr.2 _ _ kn (xu _ xx)).mpr (.inl ⟨rfl,rfl⟩),
      fun h y hn ne sy => (tr.2 _ _ hn (pair_domain sm sy).2).mpr (.inr ⟨ne,sy⟩)⟩)
  have rows (x : V.obj) (xx : V.mem x X) : sharpEMReplaces V U n k s x (V.app F x) := by
    have tm := (stock _).mp (fm.2 _ xx).1
    exact ⟨tm,map_at tm (read _ xx).1,fun h hn hk =>
      map_at tm ((read _ xx).2 _ _ hn hk (sm.2 _ hn).2)⟩
  refine ⟨F,D,fm,fun x y xx yx e => ?_,rows⟩
  exact (rows _ xx).2.1.symm.trans ((congrArg (fun t => V.app t k) e).trans (rows _ yx).2.1)

/-- The sections contain their own moving graphs. Reading an arbitrary
pair of assignments therefore needs no order condition on the tuples. -/
theorem sharp_actual_em_context_sections (fm : V.Map F δ D)
    (left : sharpEMTupleSection V n F i B C S r T)
    (right : sharpEMTupleSection V n F i B C S q T) :
    sharpEMTupleAgreement V B i n U C S (V.app F r) (V.app F q) := by
  obtain ⟨s,A,K,W,Z,α,Y,rs,⟨sm,m⟩,_,p⟩ := left
  obtain ⟨t,A',K',W',Z',β,Y',qt,⟨tm,l⟩,_,p'⟩ := right
  have aa := V.laws.ext A A' (fun z => (m.names z).trans (l.names z).symm)
  subst A'
  have kk := V.laws.ext K K' (fun z => (m.key z).trans (l.key z).symm)
  subst K'
  have ww := V.laws.ext W W' (fun z => (m.words z).trans (l.words z).symm)
  subst W'
  rw [map_at fm rs,map_at fm qt]
  intro a b am bm ab c cc
  obtain ⟨R,rel⟩ := V.relate V.omega K
    (push A (push n (push a (push b (push s (push t (push V.empty (V.env (V.succ V.empty)))))))))
    (fun u =>
      (∃ x, V.mem x (u 2) ∧ u 1 = V.ordered (u 9) x ∧
        V.atPair (u 4) (u 0) x ∧ V.atPair (u 5) (u 0) x) ∨
      (∃ k x y, V.mem k (u 3) ∧ u 1 = V.ordered (u 8) k ∧
        V.atPair (u 6) k x ∧ V.atPair (u 7) k y ∧
        V.atPair (u 4) (u 0) x ∧ V.atPair (u 5) (u 0) y)) (by int16410)
  change V.Rel V.omega K R (fun h e =>
    (∃ x, V.mem x A ∧ e = V.ordered (V.succ V.empty) x ∧ V.atPair a h x ∧ V.atPair b h x) ∨
    (∃ k x y, V.mem k n ∧ e = V.ordered V.empty k ∧ V.atPair s k x ∧ V.atPair t k y ∧
      V.atPair a h x ∧ V.atPair b h y)) at rel
  obtain ⟨w,wm,letter⟩ := select rel (fun h hw => by
    have ha := (am.2 _ hw).2
    have hb := (bm.2 _ hw).2
    rcases ab h hw with ⟨eq,fx⟩|⟨k,kn,ka,kb⟩
    · have xf : V.mem (V.app a h) A := (m.names _).mpr
        (fx.elim Or.inr (fun xi => .inl ((V.mem_succ _ _).mpr (.inl xi))))
      exact ⟨_,(m.key _).mpr (.inr ⟨_,xf,rfl⟩),.inl ⟨_,xf,rfl,ha,eq.symm ▸ hb⟩⟩
    · exact ⟨_,(m.key _).mpr (.inl ⟨_,kn,rfl⟩),
        .inr ⟨k,_,_,kn,rfl,(sm.2 _ kn).2,(tm.2 _ kn).2,ka.symm ▸ ha,kb.symm ▸ hb⟩⟩)
  have hw := (m.words _).mpr wm
  have read (h : V.obj) (hn : V.mem h V.omega) :
      V.app (V.app α w) h = V.app a h ∧ V.app (V.app β w) h = V.app b h := by
    have edge := (wm.2 _ hn).2
    rcases letter h hn with ⟨x,xf,e,ax,bx⟩|⟨k,x,y,kn,e,sx,ty,ax,by'⟩
    · rw [e] at edge
      exact ⟨(m.fix _ _ _ hw hn xf edge).trans (map_at am ax).symm,
        (l.fix _ _ _ hw hn xf edge).trans (map_at bm bx).symm⟩
    · rw [e] at edge
      exact ⟨(m.mov _ _ _ hw hn kn edge).trans ((map_at sm sx).trans (map_at am ax).symm),
        (l.mov _ _ _ hw hn kn edge).trans ((map_at tm ty).trans (map_at bm by').symm)⟩
  have eq {u v P : V.obj} (um : V.Map u V.omega P) (vm : V.Map v V.omega U)
      (agree : ∀ h, V.mem h V.omega → V.app u h = V.app v h) : u = v :=
    V.map_ext ⟨um.1,fun h hn => ⟨(agree _ hn).symm ▸ (vm.2 _ hn).1,(um.2 _ hn).2⟩⟩ vm agree
  have wa := eq ((m.full _).mpr ⟨w,hw,rfl⟩) am (fun _ hn => (read _ hn).1)
  have wb := eq ((l.full _).mpr ⟨w,hw,rfl⟩) bm (fun _ hn => (read _ hn).2)
  rw [← wa,← wb]
  exact (p.2 _ _ cc hw).symm.trans (p'.2 _ _ cc hw)

/-- Pad each prescribed row to omega. Only the first n slots will be used.
The ordinal bound can therefore be chosen before n and the surrounding tuple. -/
private theorem fixedPad {f : V.obj} (fm : V.Map f δ X) (rows : V.Map F X D)
    (maps : ∀ x, V.mem x X → V.Map (V.app F x) n U)
    (nw : V.sub n V.omega) (iu : V.mem i U) :
    ∃ H A, V.Map H δ A ∧ ∀ r, V.mem r δ → V.Map (V.app H r) V.omega U ∧
      ∀ h, V.mem h n → V.app (V.app H r) h = V.app (V.app F (V.app f r)) h := by
  obtain ⟨A,stock⟩ := V.map_space V.omega U
  obtain ⟨R,rel⟩ := V.relate δ A (push f (push F (V.env n))) (fun w =>
    ∃ x z, V.atPair (w 2) (w 0) x ∧ V.atPair (w 3) x z ∧
      ∀ h y, V.mem h (w 4) → V.atPair z h y → V.atPair (w 1) h y) (by int16410)
  change V.Rel δ A R (fun r t => ∃ x z, V.atPair f r x ∧ V.atPair F x z ∧
    ∀ h y, V.mem h n → V.atPair z h y → V.atPair t h y) at rel
  obtain ⟨H,hm,read⟩ := select rel (fun r rd => by
    have xx := (fm.2 _ rd).1
    have zm := maps _ xx
    obtain ⟨t,tr⟩ := V.relate V.omega U (push n (V.env (V.app F (V.app f r))))
      (fun w => V.mem (w 0) (w 2) → V.atPair (w 3) (w 0) (w 1)) (by int16410)
    change V.Rel V.omega U t (fun h y => V.mem h n → V.atPair (V.app F (V.app f r)) h y) at tr
    obtain ⟨u,um,ur⟩ := select tr (fun h _ => by
      by_cases hn : V.mem h n
      · exact ⟨_,(zm.2 _ hn).1,fun _ => (zm.2 _ hn).2⟩
      exact ⟨i,iu,fun yes => (hn yes).elim⟩)
    refine ⟨u,(stock _).mpr um,_,_,(fm.2 _ rd).2,(rows.2 _ xx).2,fun h y hn hy => ?_⟩
    have eq := (map_at zm (ur _ (nw _ hn) hn)).symm.trans (map_at zm hy)
    exact eq ▸ (um.2 _ (nw _ hn)).2)
  refine ⟨H,A,hm,fun r rd => ?_⟩
  have tm := (stock _).mp (hm.2 _ rd).1
  obtain ⟨x,z,rx,xz,w⟩ := read _ rd
  rw [← map_at rows xz,← map_at fm rx] at w
  exact ⟨tm,fun _ hn => map_at tm (w _ _ hn ((maps _ (fm.2 _ rd).1).2 _ hn).2)⟩

private theorem fixedImage {f A : V.obj} (fm : V.Map f δ X) (inj : V.InjOn f δ)
    (sub : V.sub A δ) (large : ¬ V.AtMost A L) :
    ∃ Y, V.sub Y X ∧ (¬ V.AtMost Y L) ∧ ∀ x, V.mem x Y → ∃ r, V.mem r A ∧ V.app f r = x := by
  obtain ⟨Y,read⟩ := V.cut X (push A (V.env f))
    (fun u => ∃ r, V.mem r (u 1) ∧ V.atPair (u 2) r (u 0)) (by int16410)
  change ∀ x, V.mem x Y ↔ V.mem x X ∧ ∃ r, V.mem r A ∧ V.atPair f r x at read
  have ay : V.AtMost A Y := by
    obtain ⟨R,rel⟩ := V.relate A Y (V.env f) (fun w => V.atPair (w 2) (w 0) (w 1)) (by int16410)
    change V.Rel A Y R (V.atPair f) at rel
    refine disjoint_codes rel (fun r ra => ?_) (fun r t x ra ta _ rx tx =>
      inj _ _ (sub _ ra) (sub _ ta) ((map_at fm rx).trans (map_at fm tx).symm))
    obtain ⟨xx,rx⟩ := fm.2 _ (sub _ ra)
    exact ⟨_,(read _).mpr ⟨xx,r,ra,rx⟩,rx⟩
  refine ⟨Y,fun _ xy => ((read _).mp xy).1,fun yl => large (IU16410.ZFCModel.trans ay yl),?_⟩
  intro x xy
  obtain ⟨r,ra,rx⟩ := ((read _).mp xy).2
  exact ⟨r,ra,map_at fm rx⟩

/-- Choose an ordinal threshold before the actual cut, length, substitution
site and surrounding tuple. Entries of the tuple and X can be arbitrary
members of U. The resulting internal graph gives every substitution on X.
On Y all codes and all negative selector domains agree simultaneously. -/
theorem sharp_actual_em_fixed_context (G : SharpEMDecoder V) (B i L : V.obj) :
    ∃ δ, V.Ordinal δ ∧ ∀ j U O C E S, sharpEMCutFrame V B j U O C E S →
      V.mem B U → V.mem i U → ∀ n k s X, V.sub n V.omega → V.mem k n →
        V.Map s n U → V.sub X U → V.AtMost δ X →
        ∃ Y F D, V.sub Y X ∧ (¬ V.AtMost Y L) ∧ V.Map F X D ∧ V.InjOn F X ∧
          (∀ x, V.mem x X → sharpEMReplaces V U n k s x (V.app F x)) ∧
          ∀ x y, V.mem x Y → V.mem y Y →
            sharpEMTupleAgreement V B i n U C S (V.app F x) (V.app F y) ∧
            sharpEMNegativeAgreement G B i n U O S (V.app F x) (V.app F y) := by
  obtain ⟨δ,od,rep⟩ := sharp_actual_em_tuple_repeat V B i V.omega G.C L
  refine ⟨δ,od,fun j U O C E S cut bu iu n k s X nw kn sm xu big => ?_⟩
  obtain ⟨f,fm,inj⟩ := big
  obtain ⟨F,D,rows,fi,repl⟩ := sharp_actual_em_replace_at sm kn xu
  obtain ⟨H,A,hm,read⟩ := fixedPad fm rows (fun x xx => (repl x xx).1) nw iu
  obtain ⟨hist,levels,last⟩ := sharp_actual_em_order_last cut.1.2
  have tr := (sharp_actual_em_history_stages cut.1.1 levels j
    ((V.mem_succ _ _).mpr (.inr rfl)) U last).1
  obtain ⟨T,Z,large,cls⟩ := rep U S H A tr bu iu hm (fun r rd => (read r rd).1)
  obtain ⟨Y,yx,size,image⟩ := fixedImage fm inj (fun _ rz => (cls _ rz).1) large
  refine ⟨Y,F,D,yx,size,rows,fi,repl,fun x y xy yy => ?_⟩
  obtain ⟨r,rz,rfl⟩ := image _ xy
  obtain ⟨t,tz,rfl⟩ := image _ yy
  obtain ⟨rd,hr⟩ := cls _ rz
  obtain ⟨td,ht⟩ := cls _ tz
  have ce := sharp_actual_em_internal_frame_codes G cut.2
  have agree : sharpEMTupleAgreement V B i n U C S (V.app F (V.app f r)) (V.app F (V.app f t)) := by
    intro a b am bm ab c cc
    refine sharp_actual_em_context_sections hm hr ht a b am bm ?_ c (ce ▸ cc)
    intro h hw
    rcases ab _ hw with fixed|⟨l,ln,la,lb⟩
    · exact .inl fixed
    exact .inr ⟨l,nw _ ln,((read _ rd).2 _ ln).trans la,((read _ td).2 _ ln).trans lb⟩
  refine ⟨agree,fun a b am bm ab p d pc dc pd => ?_⟩
  exact (sharp_actual_em_negative_domain G cut pc dc pd am).trans
    ((not_congr (agree a b am bm ab p (ce.symm ▸ pc))).trans
      (sharp_actual_em_negative_domain G cut pc dc pd bm).symm)

/-- In a legal gap all rows are later tuples in the original class J,
even off the homogeneous subset. The proof never separates on J. -/
theorem sharp_actual_em_fixed_gap (G : SharpEMDecoder V) (B i L : V.obj) :
    ∃ δ, V.Ordinal δ ∧ ∀ j U O C E S, sharpEMCutFrame V B j U O C E S →
      V.sub B i → V.mem i j → ∀ (J : V.obj → Prop) n k s X,
        V.mem n V.omega → V.mem k n → sharpEMFrameLater V U J i n s →
        V.sub X U → V.AtMost δ X →
        (∀ x, V.mem x X → J x ∧ ¬ V.mem x i ∧
          (∀ h, V.mem h n → V.mem h k → V.mem (V.app s h) x) ∧
          (∀ h, V.mem h n → V.mem k h → V.mem x (V.app s h))) →
        ∃ Y F D, V.sub Y X ∧ (¬ V.AtMost Y L) ∧ V.Map F X D ∧ V.InjOn F X ∧
          (∀ x, V.mem x X → sharpEMFrameLater V U J i n (V.app F x) ∧
            V.app (V.app F x) k = x ∧ ∀ h, V.mem h n → h ≠ k → V.app (V.app F x) h = V.app s h) ∧
          ∀ x y, V.mem x Y → V.mem y Y →
            sharpEMTupleAgreement V B i n U C S (V.app F x) (V.app F y) ∧
            sharpEMNegativeAgreement G B i n U O S (V.app F x) (V.app F y) := by
  obtain ⟨δ,od,ctx⟩ := sharp_actual_em_fixed_context G B i L
  refine ⟨δ,od,fun j U O C E S cut bi ij J n k s X nw kn ls xu big gap => ?_⟩
  obtain ⟨_,bu,ju,_⟩ := sharp_actual_em_history_mark bi cut.1.1 ij (sharp_actual_em_order_last cut.1.2)
  obtain ⟨Y,F,D,yx,size,fm,inj,rows,agree⟩ :=
    ctx j U O C E S cut bu (ju _ ij) n k s X (V.omega_ord.1 _ nw) kn ls.1 xu big
  refine ⟨Y,F,D,yx,size,fm,inj,fun x xx => ?_,agree⟩
  obtain ⟨jx,xi,lo,hi⟩ := gap x xx
  exact ⟨(rows _ xx).later ls jx xi lo hi,(rows _ xx).2⟩

end IU13B2.Dyadic.InternalTree.Loom
