import IU846CutProduct

open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (NN Mass Q permits)
namespace IU846.Weight
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
noncomputable section
variable {z : d.ZF} {x b : Money z} {p t : Frac z}

theorem timesZero (b : Money z) : times 0 b = 0 := by
  refine le_antisymm ((zf842 z).compareCuts (times 0 b).ok (0 : Money z).ok ?_) (Mass.nn _)
  intro q e
  obtain ⟨_,_,_,u⟩ := (readTimes 0 b q).mp e
  exact ((zf842 z).noEmptyEntry _ _ u).elim

theorem timesUnit (b : Money z) : times 1 b = b := by
  have h := zf842 z
  apply le_antisymm
  · apply h.compareCuts (times 1 b).ok b.ok
    intro q e
    obtain ⟨t,pt,tb,v⟩ := (readTimes 1 b q).mp e
    have lt := (Q.ltOne _).mpr ((Mass.isOne.2 _ _ (q * recip t pt).ratOf).mp v)
    exact h.downQ b.ok tb (lt_of_lt_of_le ((divLess pt _ _).mp lt) (qmulUnit t).1)
  · apply h.compareCuts b.ok (times 1 b).ok
    intro q qb
    obtain ⟨t,tb,qt⟩ := h.upQ b.ok qb
    have pt := lt_of_le_of_lt (Q.nonneg _) qt
    exact (readTimes _ _ _).mpr ⟨t,pt,tb,
      (Mass.isOne.2 _ _ (q * recip t pt).ratOf).mpr
        ((Q.ltOne _).mp ((divLess pt _ _).mpr (lt_of_lt_of_le qt (qmulUnit t).2)))⟩

theorem multiplyPermit (q : Frac z) (a : permits x.val q)
    (pt : 0 < t) (tb : t.below b.val) : permits (times x b).val (q*t) := by
  rcases a with e|e
  · exact .inl (by change q.n*t.n = 0; rw [e,zero_mul])
  have ew : q.n*t.n*t.d*q.d = q.n*(q.d*t.d*t.n) := by ac_rfl
  have le : q*t*recip t pt ≤ q := ew.le
  exact .inr ((readTimes _ _ _).mpr ⟨t,pt,tb,(zf842 z).lowerQ x.ok e le⟩)

theorem dividePermit (a : permits (times x b).val p) (pb : 0 < b) :
    ∃ v : Frac z, 0 < v ∧ v.below b.val ∧
      ∀ t : Frac z, ∀ pt : 0 < t, v ≤ t → permits x.val (p*recip t pt) := by
  rcases a with e|e
  · have h := (Mass.read_lt 0 b).mpr (by rw [Mass.realZero]; exact pb)
    obtain ⟨v,vb,pv⟩ := (zf842 z).upQ b.ok h
    exact ⟨v,pv,vb,fun t _ _ => .inl (by change p.n*t.d = 0; rw [e,zero_mul])⟩
  obtain ⟨v,pv,vb,dv⟩ := (readTimes _ _ _).mp e
  refine ⟨v,pv,vb,?_⟩
  intro t pt vt
  obtain ⟨q,qx,dq⟩ := (zf842 z).upQ x.ok dv
  exact .inr ((zf842 z).downQ x.ok qx ((divLess pt p q).mpr
    (lt_of_lt_of_le ((divLess pv p q).mp dq) (qmulLeft q vt))))

theorem timesRightZero (x : Money z) : times x 0 = 0 := by
  refine le_antisymm ((zf842 z).compareCuts (times x 0).ok (0 : Money z).ok ?_) (Mass.nn _)
  intro q e
  obtain ⟨_,_,u,_⟩ := (readTimes x 0 q).mp e
  exact ((zf842 z).noEmptyEntry _ _ u).elim

theorem timesAdd (x y b : Money z) :
    times (x+y) b = times x b + times y b := by
  have h := zf842 z
  rcases (Mass.nn b).eq_or_lt with bz|pb
  · subst b
    rw [timesRightZero,timesRightZero,timesRightZero,zero_add]
  apply le_antisymm
  · apply h.compareCuts (times (x+y) b).ok (times x b + times y b).ok
    intro p e
    obtain ⟨t,pt,tb,v⟩ := (readTimes _ _ _).mp e
    obtain ⟨q,r,qx,ry,lt⟩ := h.budgetSplit x.ok y.ok (Mass.sum x y) _ v
    exact h.budgetBound (times x b).ok (times y b).ok (Mass.sum _ _)
      (multiplyPermit (x := x) (b := b) q qx pt tb)
      (multiplyPermit (x := y) (b := b) r ry pt tb)
      (lt_of_lt_of_le ((divLess pt _ _).mp lt) (qmulSum _ _ _).1)
  · apply h.compareCuts (times x b + times y b).ok (times (x+y) b).ok
    intro p e
    obtain ⟨q,r,qx,ry,lt⟩ := h.budgetSplit (times x b).ok (times y b).ok (Mass.sum _ _) _ e
    obtain ⟨v,pv,vb,dv⟩ := dividePermit (x := x) qx pb
    obtain ⟨w,pw,wb,dw⟩ := dividePermit (x := y) ry pb
    have go (t : Frac z) (pt : 0 < t) (tb : t.below b.val) (vt : v ≤ t) (wt : w ≤ t) :
        p.below (times (x+y) b).val := by
      have pr : 0 < recip t pt := (Q.positive _).mpr t.pos
      exact (readTimes _ _ _).mpr ⟨t,pt,tb,h.budgetBound x.ok y.ok (Mass.sum _ _)
        (dv t pt vt) (dw t pt wt) (lt_of_lt_of_le (qmulStrict lt pr) (qmulSum q r _).1)⟩
    rcases Q.compareOr v w with vw|wv
    · exact go w pw wb vw.le le_rfl
    · exact go v pv vb le_rfl wv

end
end IU846.Weight
