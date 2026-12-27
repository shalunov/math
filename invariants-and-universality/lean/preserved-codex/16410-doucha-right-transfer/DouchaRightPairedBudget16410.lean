import DouchaRightWordPatch16410

/-! One paired transfer retains the same original rational budget and
every designated same-factor edge. No infimum comparison is asserted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

private theorem image_mul {F U : GroupCode M} {f x y : M.obj}
    (emb : Embedding F U f) (lit : ∀ x, M.mem x F.carrier → M.app f x = x)
    (hx : M.mem x F.carrier) (hy : M.mem y F.carrier) :
    F.prod x y = U.prod x y := by
  simpa only [lit _ (product_mem F hx hy),lit _ hx,lit _ hy] using emb.1.2.2 x y hx hy

private theorem image_inverse {F U : GroupCode M} {f a : M.obj}
    (emb : Embedding F U f) (lit : ∀ x, M.mem x F.carrier → M.app f x = x)
    (ha : M.mem a F.carrier) :
    F.inverse a = U.inverse a := by
  have hi := inverse_mem F ha
  have ah := lit _ ha ▸ (emb.1.1.2 _ ha).1
  have ih := lit _ hi ▸ (emb.1.1.2 _ hi).1
  have id : F.id = U.id := (lit _ F.unit_mem).symm.trans emb.1.2.1
  have eq : U.prod (F.inverse a) a = U.id :=
    (image_mul emb lit hi ha).symm.trans ((F.inv_law _ ha).1.trans id)
  calc
    F.inverse a = U.prod (F.inverse a) U.id := (U.unit_law _ ih).2.symm
    _ = U.prod (F.inverse a) (U.prod a (U.inverse a)) :=
      congrArg (U.prod (F.inverse a)) (U.inv_law _ ah).2.symm
    _ = U.prod (U.prod (F.inverse a) a) (U.inverse a) :=
      (U.assoc _ _ _ ih ah (inverse_mem U ah)).symm
    _ = U.prod U.id (U.inverse a) := congrArg (fun b => U.prod b (U.inverse a)) eq
    _ = U.inverse a := (U.unit_law _ (inverse_mem U ah)).1

/-- One original same-factor cut, with exact actual radius object. -/
def SameFactorCut (M : ZFCModel.{0}) (F : GroupCode M) (d x y code : M.obj) : Prop :=
  ∃ q : Radius M, code = M.ordered q.num q.den ∧ M.mem x F.carrier ∧
    M.mem y F.carrier ∧ q.small d x y

theorem designated_cut_iff {F U : GroupCode M} {f d a x y : M.obj}
    (emb : Embedding F U f) (lit : ∀ x, M.mem x F.carrier → M.app f x = x)
    (D : MetricCuts F d) (ha : M.mem a F.carrier) (hx : M.mem x F.carrier) (hy : M.mem y F.carrier)
    (q : Radius M) :
    (q.small d x y ↔ q.small d (U.prod x (U.inverse a)) (U.prod y (U.inverse a))) ∧
    (q.small d x y ↔ q.small d (U.prod a x) (U.prod a y)) := by
  have ha' := inverse_mem F ha
  have e := image_inverse emb lit ha
  refine ⟨?_,?_⟩
  · have ex := (image_mul emb lit hx ha').trans (congrArg (U.prod x) e)
    have ey := (image_mul emb lit hy ha').trans (congrArg (U.prod y) e)
    simpa only [ex,ey] using (D.right _ x y ha' hx hy q)
  · simpa only [image_mul emb lit ha hx, image_mul emb lit ha hy] using
      (D.left _ x y ha hx hy q)

private theorem shift_right {F U : GroupCode M} {f d a x y code : M.obj}
    (emb : Embedding F U f) (lit : ∀ x, M.mem x F.carrier → M.app f x = x)
    (D : MetricCuts F d) (ha : M.mem a F.carrier) (E : SameFactorCut M F d x y code) :
    SameFactorCut M F d (U.prod x (U.inverse a)) (U.prod y (U.inverse a)) code := by
  obtain ⟨q,eq,hx,hy,hit⟩ := E
  have ha' := inverse_mem F ha
  have inv := image_inverse emb lit ha
  have xeq := (image_mul emb lit hx ha').trans (congrArg (U.prod x) inv)
  have yeq := (image_mul emb lit hy ha').trans (congrArg (U.prod y) inv)
  exact ⟨q,eq,xeq ▸ product_mem F hx ha',yeq ▸ product_mem F hy ha',
    (designated_cut_iff emb lit D ha hx hy q).1.mp hit⟩

private theorem shift_left {F U : GroupCode M} {f d a x y code : M.obj}
    (emb : Embedding F U f) (lit : ∀ x, M.mem x F.carrier → M.app f x = x)
    (D : MetricCuts F d) (ha : M.mem a F.carrier) (E : SameFactorCut M F d x y code) :
    SameFactorCut M F d (U.prod a x) (U.prod a y) code := by
  obtain ⟨q,eq,hx,hy,hit⟩ := E
  exact ⟨q,eq,(image_mul emb lit ha hx) ▸ product_mem F ha hx,
    (image_mul emb lit ha hy) ▸ product_mem F ha hy,
    (designated_cut_iff emb lit D ha hx hy q).2.mp hit⟩

private theorem left_paired_row {L U : GroupCode M} {R f g d h B x y code : M.obj}
    (emb : Embedding L U f) (lit : ∀ x, M.mem x L.carrier → M.app f x = x)
    (E : SameFactorCut M L d x y code) :
    PairedRow M M.omega M.empty L.carrier R f g d h B x y code := by
  obtain ⟨q,eq,hx,hy,hit⟩ := E
  exact ⟨q.num,q.den,eq,radius_valid q,.inl ⟨x,y,hx,hy,
    (by simpa only [lit _ hx] using (emb.1.1.2 _ hx).2),
    (by simpa only [lit _ hy] using (emb.1.1.2 _ hy).2),
    (cut_test_iff q _ _ _).mpr hit⟩⟩

private theorem right_paired_row {R U : GroupCode M} {L f g d h B x y code : M.obj}
    (emb : Embedding R U g) (lit : ∀ x, M.mem x R.carrier → M.app g x = x)
    (E : SameFactorCut M R h x y code) :
    PairedRow M M.omega M.empty L R.carrier f g d h B x y code := by
  obtain ⟨q,eq,hx,hy,hit⟩ := E
  exact ⟨q.num,q.den,eq,radius_valid q,.inr (.inl ⟨x,y,hx,hy,
    (by simpa only [lit _ hx] using (emb.1.1.2 _ hx).2),
    (by simpa only [lit _ hy] using (emb.1.1.2 _ hy).2),
    (cut_test_iff q _ _ _).mpr hit⟩)⟩

/-- Two genuinely coded columns. Each of the two changed rows uses one
certified factor, which can differ from the factor at the other row. -/
theorem right_transfer_paired_budget {L R U : GroupCode M}
    {Q f g d h B n i a l r p q costs sums top radiusNum radiusDen : M.obj}
    (lEmb : Embedding L U f) (lLit : ∀ x, M.mem x L.carrier → M.app f x = x)
    (rEmb : Embedding R U g) (rLit : ∀ x, M.mem x R.carrier → M.app g x = x)
    (lMetric : MetricCuts L d) (rMetric : MetricCuts R h)
    (aL : M.mem a L.carrier) (aR : M.mem a R.carrier)
    (hn : M.mem n M.omega) (jN : M.mem (M.succ i) n)
    (WL : M.Map l n U.carrier) (WR : M.Map r n U.carrier)
    (P : WordScan U l n p) (S : WordScan U r n q)
    (E : M.Map costs n Q)
    (rows : AllRows M M.omega M.empty L.carrier R.carrier f g d h B n l r costs)
    (same : ∀ t, t = i ∨ t = M.succ i →
      SameFactorCut M L d (M.app l t) (M.app r t) (M.app costs t) ∨
      SameFactorCut M R h (M.app l t) (M.app r t) (M.app costs t))
    (tape : TapeCode M M.omega M.empty M.one Q n top costs sums)
    (bound : IsRadius M M.omega M.empty radiusNum radiusDen)
    (last : Terminal M M.omega M.empty M.one n sums radiusNum radiusDen) :
    ∃ l' r' p' q', RightWordPatch M U n i a l p l' p' ∧ RightWordPatch M U n i a r q r' q' ∧
      AllRows M M.omega M.empty L.carrier R.carrier f g d h B n l' r' costs ∧
      PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id L.carrier R.carrier f g d h B
        (M.app p n) (M.app q n) radiusNum radiusDen := by
  classical
  have au : M.mem a U.carrier := lLit _ aL ▸ (lEmb.1.1.2 _ aL).1
  obtain ⟨l',p',LP⟩ := right_word_patch U hn jN au WL P
  obtain ⟨r',q',RP⟩ := right_word_patch U hn jN au WR S
  have newRows : AllRows M M.omega M.empty L.carrier R.carrier f g d h B n l' r' costs := by
    intro t x y c tn tx ty tc
    rw [← map_at LP.word tx,← map_at RP.word ty,← map_at E tc]
    by_cases ti : t = i
    · subst t
      rw [LP.rowHere,RP.rowHere]
      exact (same i (.inl rfl)).elim
        (fun H => left_paired_row lEmb lLit (shift_right lEmb lLit lMetric aL H))
        (fun H => right_paired_row rEmb rLit (shift_right rEmb rLit rMetric aR H))
    · by_cases tj : t = M.succ i
      · rw [tj,LP.rowAfter,RP.rowAfter]
        exact (same (M.succ i) (.inr rfl)).elim
          (fun H => left_paired_row lEmb lLit (shift_left lEmb lLit lMetric aL H))
          (fun H => right_paired_row rEmb rLit (shift_left rEmb rLit rMetric aR H))
      · rw [LP.rest _ tn ti tj,RP.rest _ tn ti tj]
        exact rows _ _ _ _ tn (WL.2 _ tn).2 (WR.2 _ tn).2 (E.2 _ tn).2
  have nn : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  exact ⟨l',r',p',q',LP,RP,newRows,bound,n,l',r',costs,sums,top,hn,LP.word,RP.word,E,
    (raw_word_value U hn LP.word).mpr ⟨p',LP.newScan,LP.final ▸ (LP.newScan.map.2 _ nn).2⟩,
    (raw_word_value U hn RP.word).mpr ⟨q',RP.newScan,RP.final ▸ (RP.newScan.map.2 _ nn).2⟩,
    newRows,tape,last⟩

end IU16410.DouchaMixed

