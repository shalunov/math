import SharpActualEMCrossFrontMin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Y W i j n s t a b p F K T : V.obj}

/-- With the upper tuple held fixed, allow all lower points, their
carriers on F, and every eligible lower tuple and assignment pair. -/
def sharpEMCrossConflict (V : ZFCModel.{0}) (Y W T j n s F p : V.obj) :=
  ∃ i K t a b, V.atPair F i K ∧ SharpEMFront V Y W i j n s t ∧
    sharpEMCrossPair V W K n s t a b ∧ ¬ (V.atPair T p a ↔ V.atPair T p b)

private def familyLater (V : ZFCModel.{0}) (Y W i n s : V.obj) :=
  V.Map s n W ∧ (∀ h x, V.mem h n → V.atPair s h x → V.mem x Y ∧ ¬ V.mem x i) ∧
    ∀ h l x y, V.mem h n → V.mem l n → V.mem h l → V.atPair s h x → V.atPair s l y → V.mem x y

private theorem familyLaterRead :
    familyLater V Y W i n s ↔ sharpEMFrameLater V W (fun u => V.mem u Y) i n s := by
  constructor
  · rintro ⟨sm,above,inc⟩
    exact ⟨sm,fun h hn => above _ _ hn (sm.2 h hn).2,
      fun h l hn ln hl => inc h l _ _ hn ln hl (sm.2 _ hn).2 (sm.2 _ ln).2⟩
  rintro ⟨sm,above,inc⟩
  refine ⟨sm,?_,?_⟩
  · intro h x hn hx
    rw [← map_at sm hx]
    exact above _ hn
  intro h l x y hn ln hl hx ly
  rw [← map_at sm hx,← map_at sm ly]
  exact inc _ _ hn ln hl

private def familyPair (V : ZFCModel.{0}) (o W K n s t a b : V.obj) :=
  V.Map a o W ∧ V.Map b o W ∧
    ∀ h x y, V.mem h o → V.atPair a h x → V.atPair b h y →
      (x = y ∧ V.mem x K) ∨ ∃ l, V.mem l n ∧ V.atPair s l x ∧ V.atPair t l y

private theorem familyPairRead (sm : V.Map s n W) (tm : V.Map t n W) :
    familyPair V V.omega W K n s t a b ↔ sharpEMCrossPair V W K n s t a b := by
  constructor
  · rintro ⟨am,bm,pair⟩
    refine ⟨am,bm,?_⟩
    intro h hw
    rcases pair _ _ _ hw (am.2 _ hw).2 (bm.2 _ hw).2 with e|⟨l,ln,lx,ly⟩
    · exact .inl e
    · exact .inr ⟨l,ln,map_at sm lx,map_at tm ly⟩
  rintro ⟨am,bm,pair⟩
  refine ⟨am,bm,?_⟩
  intro h x y hw hx hy
  rw [← map_at am hx,← map_at bm hy]
  rcases pair h hw with e|⟨l,ln,lx,ly⟩
  · exact .inl e
  · exact .inr ⟨l,ln,lx ▸ (sm.2 _ ln).2,ly ▸ (tm.2 _ ln).2⟩

private def familyConflict (V : ZFCModel.{0}) (o z Y W T j n s F p : V.obj) :=
  ∃ i K t a b, V.atPair F i K ∧ V.mem i Y ∧ V.mem n o ∧ V.mem z n ∧
    familyLater V Y W i n s ∧ familyLater V Y W i n t ∧
    V.atPair s z j ∧ V.atPair t z i ∧ V.mem i j ∧
    (∀ h x, V.mem h n → h ≠ z → V.atPair s h x → V.atPair t h x) ∧
    familyPair V o W K n s t a b ∧ ¬ (V.atPair T p a ↔ V.atPair T p b)

private theorem familyConflictRead :
    familyConflict V V.omega V.empty Y W T j n s F p ↔ sharpEMCrossConflict V Y W T j n s F p := by
  constructor
  · rintro ⟨i,K,t,a,b,ik,iy,nw,zn,gs,gt,hi,lo,ij,rest,ab,diff⟩
    have ls := familyLaterRead.mp gs
    have lt := familyLaterRead.mp gt
    exact ⟨i,K,t,a,b,ik,⟨iy,nw,zn,ls,lt,map_at ls.1 hi,map_at lt.1 lo,ij,
      fun h hn ne => (map_at lt.1 (rest h _ hn ne (ls.1.2 _ hn).2)).symm⟩,
      (familyPairRead ls.1 lt.1).mp ab,diff⟩
  rintro ⟨i,K,t,a,b,ik,f,pair,diff⟩
  have sm := f.upper.1
  have tm := f.lower.1
  refine ⟨i,K,t,a,b,ik,f.base,f.len,f.zero,familyLaterRead.mpr f.upper,
    familyLaterRead.mpr f.lower,f.hi ▸ (sm.2 _ f.zero).2,f.lo ▸ (tm.2 _ f.zero).2,
    f.step,?_,(familyPairRead sm tm).mpr pair,diff⟩
  intro h x hn ne hx
  rw [← map_at sm hx,f.rest h hn ne]
  exact (tm.2 _ hn).2

/-- Separate the conflicting codes over all carriers represented in F.
The graph and the upper tuple are parameters throughout the separation. -/
theorem sharp_actual_em_cross_conflicts (V : ZFCModel.{0}) (Y W T j n s F C : V.obj) :
    ∃ X, ∀ c, V.mem c X ↔ V.mem c C ∧ sharpEMCrossConflict V Y W T j n s F c := by
  let env := push V.omega (push V.empty (push Y (push W (push T
    (push j (push n (push s (V.env F))))))))
  obtain ⟨X,cut⟩ := V.cut C env
    (fun v => familyConflict V (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 0))
    (by
      unfold familyConflict familyLater familyPair
      repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.equal
                   | apply D.both | apply D.either | apply D.iff | apply D.neg
                   | apply D.imp | apply D.some | apply D.every)
  exact ⟨X,fun c => (cut c).trans (and_congr Iff.rfl familyConflictRead)⟩

/-- A single least rank suffices simultaneously for all lower points
and all their carriers, with the upper tuple unchanged. -/
theorem sharp_actual_em_cross_family (G : SharpEMDecoder V) (pc : V.mem p G.C)
    (bad : sharpEMCrossConflict V Y W T j n s F p) :
    ∃ r, V.mem r G.C ∧ sharpEMCrossConflict V Y W T j n s F r ∧
      ∀ c, V.mem c G.C → V.mem (V.app G.K c) (V.app G.K r) →
        ¬ sharpEMCrossConflict V Y W T j n s F c := by
  obtain ⟨X,read⟩ := sharp_actual_em_cross_conflicts V Y W T j n s F G.C
  obtain ⟨B,cut⟩ := V.cut V.omega (push X (V.env G.K))
    (fun v => ∃ c, V.mem c (v 1) ∧ V.atPair (v 2) c (v 0)) (by int16410)
  change ∀ k, V.mem k B ↔ V.mem k V.omega ∧ ∃ c, V.mem c X ∧ V.atPair G.K c k at cut
  have witness (c) (cc : V.mem c G.C) (conf : sharpEMCrossConflict V Y W T j n s F c) :
      V.mem (V.app G.K c) B :=
    (cut _).mpr ⟨(G.rank.2 _ cc).1,c,(read c).mpr ⟨cc,conf⟩,(G.rank.2 _ cc).2⟩
  obtain ⟨k,kb,least⟩ := V.laws.foundation B (nonempty_set (witness p pc bad))
  obtain ⟨_,r,rx,rk⟩ := (cut k).mp kb
  obtain ⟨rc,conf⟩ := (read r).mp rx
  exact ⟨r,rc,conf,fun c cc cr fail => least _ (map_at G.rank rk ▸ cr) (witness c cc fail)⟩

end IU13B2.Dyadic.InternalTree.Loom
