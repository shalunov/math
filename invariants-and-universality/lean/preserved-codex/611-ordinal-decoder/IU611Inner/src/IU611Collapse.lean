import IU611Fold

/-! Totality and uniqueness of the collapse graph. No ambient
well-foundedness of the model's membership relation is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}
variable {r : M.obj}

theorem foldExists (hw : WF M b r) : ∃ f, Fold M b r f := by
  obtain ⟨d,f,hd,hf,mx⟩ := foldMax hw
  suffices sub : M.sub b d by rw [subExt sub hd.1];exact ⟨f,hf⟩
  intro i hi
  apply Classical.byContradiction
  intro bad
  obtain ⟨c,hc⟩ := separate b (P:=fun x => ¬ M.mem x d) (by fo)
  have ic := (hc _).mpr ⟨hi,bad⟩
  obtain ⟨x,hx,mn⟩ := hw c (fun _ h => ((hc _).mp h).1) (fun k => z.empty_spec _ (k ▸ ic))
  obtain ⟨xb,xd⟩ := (hc _).mp hx
  have preds (j) (hj : M.mem j b) (h : M.atPair r j x) : M.mem j d :=
    Classical.byContradiction fun e => mn _ ((hc _).mpr ⟨hj,e⟩) h
  let u := adjoin M x d
  have down : Down M b r u := by
    have s : M.sub u b := fun _ h => (adjoinH.mp h).elim (hd.1 _) (fun e => e.symm ▸ xb)
    refine ⟨s,fun j hj k hk l => adjoinH.mpr (.inl ?_)⟩
    rcases adjoinH.mp hj with h|rfl
    · exact hd.2 _ h _ hk l
    exact preds _ hk l
  obtain ⟨v,hv⟩ := separate (M.sUnion (M.sUnion f))
    (P:=fun y => ∃ j, M.mem j d ∧ M.atPair r j x ∧ M.atPair f j y) (by fo)
  have vy (y) : M.mem y v ↔ ∃ j, M.mem j d ∧ M.atPair r j x ∧ M.atPair f j y := by
    rw [hv]
    apply and_iff_right_of_imp
    rintro ⟨j,_,_,h⟩
    exact (z.union_spec ..).mpr ⟨M.pair j y,(z.union_spec ..).mpr
      ⟨_,h,(z.pair_spec ..).mpr (.inr rfl)⟩,(z.pair_spec ..).mpr (.inr rfl)⟩
  let R := fun j y => M.atPair f j y ∨ (j = x ∧ y = v)
  have tot (j) (hj : M.mem j u) : ∃ y, R j y ∧ ∀ w, R j w → w = y := by
    rcases adjoinH.mp hj with h|rfl
    · refine ⟨_,.inl (hf.1.2 _ h),?_⟩
      rintro w (e|⟨rfl,_⟩)
      · exact (val hf.1 e).2
      exact (xd h).elim
    refine ⟨_,.inr ⟨rfl,rfl⟩,?_⟩
    rintro w (e|⟨_,e⟩)
    · exact (xd (val hf.1 e).1).elim
    exact e
  obtain ⟨g,hg,k⟩ := buildGraph u (R:=R) (by unfold R;fo) tot
  have xu : M.mem x u := adjoinH.mpr (.inr rfl)
  have gx : M.app g x = v := ((k _ xu).resolve_left (fun e => xd (val hf.1 e).1)).2
  have eq (j) (hj : M.mem j d) : M.app g j = M.app f j :=
    (val hf.1 ((k j (adjoinH.mpr (.inl hj))).resolve_right fun h => xd (h.1 ▸ hj))).2
  refine xd (mx x _ ⟨_,_,down,⟨hg,?_⟩,xu,hg.2 _ xu⟩)
  intro j hj y
  have jd (l) (hl : M.mem l u) (rl : M.atPair r l j) : M.mem l d := by
    rcases adjoinH.mp hj with h|rfl
    · exact hd.2 _ h _ (down.1 _ hl) rl
    exact preds _ (down.1 _ hl) rl
  have e : M.mem y (M.app g j) ↔ ∃ l, M.mem l d ∧ M.atPair r l j ∧ M.atPair f l y := by
    rcases adjoinH.mp hj with h|rfl
    · rw [eq _ h,hf.2 _ h]
    rw [gx,vy]
  rw [e]
  constructor
  · rintro ⟨l,hl,rl,fl⟩
    have lu : M.mem l u := adjoinH.mpr (.inl hl)
    rw [(val hf.1 fl).2,←eq _ hl]
    exact ⟨_,lu,rl,hg.2 _ lu⟩
  rintro ⟨l,hl,rl,gl⟩
  have ld := jd _ hl rl
  rw [(val hg gl).2,eq _ ld]
  exact ⟨_,ld,rl,hf.1.2 _ ld⟩

theorem rangeExists (hf : GraphOn M f b) :
    ∃ t, ∀ y, M.mem y t ↔ ∃ i, M.mem i b ∧ M.atPair f i y :=
  replace b (R:=fun i y => M.atPair f i y) (by fo)
    (fun i hi => ⟨_,hf.2 i hi,fun _ h => (val hf h).2⟩)

theorem Fold.wf (h : Fold M b r f) : WF M b r := by
  intro c sub ne
  obtain ⟨g,hg,gs⟩ := restrictFn h.1 sub
  obtain ⟨v,hv⟩ := rangeExists hg
  obtain ⟨i,hi,_⟩ := z.foundation _ ne
  have m := (hv _).mpr ⟨_,hi,hg.2 _ hi⟩
  obtain ⟨y,hy,mn⟩ := z.foundation v (fun e => z.empty_spec _ (e ▸ m))
  obtain ⟨x,hx,k⟩ := (hv _).mp hy
  refine ⟨_,hx,fun j hj rj => ?_⟩
  rw [(val hg k).2,restricted h.1 hg gs hx] at mn
  exact mn _ ((h.2 _ (sub _ hx) _).mpr ⟨_,sub _ hj,rj,gs _ (hg.2 _ hj)⟩)
    ((hv _).mpr ⟨_,hj,hg.2 _ hj⟩)

theorem Fold.trans (h : Fold M b r f) (k : ∀ y, M.mem y t ↔ ∃ i, M.mem i b ∧ M.atPair f i y) :
    M.isTrans t := by
  intro x hx y hy
  obtain ⟨i,hi,hx⟩ := (k _).mp hx
  rw [(val h.1 hx).2] at hy
  obtain ⟨j,hj,_,e⟩ := (h.2 i hi _).mp hy
  exact (k _).mpr ⟨j,hj,e⟩

end IU611.L
