import SharpActualEMHomogeneous
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ w i b v u K d X : V.obj} {P : V.obj → Prop}

/-- With exactly one moving name, every assignment over the anchor is
allowed, and the compared cuts and assignments may both change. -/
theorem SharpEMContext.one {z : V.obj} (h : SharpEMContext V B P i b v z u K d X)
    (zv : V.mem z v) (bk : V.mem B K) (uk : V.sub u K)
    {x y j U O C E S j' W Q D F T a g : V.obj}
    (xx : V.mem x X) (yx : V.mem y X) (uj : V.mem u j)
    (left : sharpEMCutSlice V B K j d) (right : sharpEMCutSlice V B K j' d)
    (cut : sharpEMCutFrame V B j U O C E S) (cut' : sharpEMCutFrame V B j' W Q D F T)
    (am : V.Map a V.omega U) (gm : V.Map g V.omega W)
    (vary : ∀ r, V.mem r V.omega → (V.app a r = V.app g r ∧ (V.app a r = B ∨ V.mem (V.app a r) i)) ∨
      (V.app a r = x ∧ V.app g r = y)) :
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair T c g) := by
  obtain ⟨s,t,sx,ty,_,same⟩ := h.sections _ _ xx yx
  have gk : V.Map g V.omega K := by
    refine ⟨gm.1,fun r rw' => ⟨?_,(gm.2 _ rw').2⟩⟩
    rcases vary _ rw' with ⟨e,eq|lt⟩|⟨_,e⟩
    · rw [← e,eq]
      exact bk
    · rw [← e]
      exact uk _ (h.height.1 _ h.anchor _ lt)
    · rw [e]
      exact uk _ (h.points _ yx).2.2.2
  have gu := sharp_em_map_widen gk (sharp_actual_em_slice_read cut left).1
  have change (r : V.obj) (rw' : V.mem r V.omega) :
      sharpEMFrameVaries V B i v s t (V.app a r) (V.app g r) := by
    rcases vary r rw' with fixed|⟨ex,ey⟩
    · exact .inl fixed
    · exact .inr ⟨z,zv,sx.trans ex.symm,ty.trans ey.symm⟩
  intro c cc
  exact ((same _ _ _ _ _ _ uj left cut).2.2 a g am gu change c cc).trans
    (sharp_actual_em_slice_agreement cut cut' left right c g cc gk)

/-- The same large set of moving points works for every internal
length and every specified coordinate at every cut of a common
subclass. The other coordinates can be chosen to make the comparison
hold. This is an existence assertion for the surrounding tuple. -/
theorem SharpEMCandidateFacts.all_lengths (h : SharpEMCandidateFacts V B γ w)
    (pi : sharpEMWordPoint V B w i) (ob : V.Ordinal b) (L : V.obj) :
    ∃ v u K d X, let P := sharpEMWordPoint V B w
      V.Ordinal v ∧ V.mem V.omega v ∧ (¬ V.AtMost X L) ∧
      SharpEMContext V B P i b v V.omega u K d X ∧ V.mem B K ∧ V.sub u K ∧
      ∀ j U O C E S, V.mem u j → sharpEMCutSlice V B K j d → sharpEMCutFrame V B j U O C E S →
        ∀ x y, V.mem x X → V.mem y X → ∀ n k, V.mem n V.omega → V.mem k n →
          ∃ s t, sharpEMFrameLater V U (fun r => P r ∧ V.mem r j) i n s ∧
            sharpEMFrameLater V U (fun r => P r ∧ V.mem r j) i n t ∧
            V.app s k = x ∧ V.app t k = y ∧ (∀ l, V.mem l n → l ≠ k → V.app s l = V.app t l) ∧
            sharpEMTupleAgreement V B i n U C S s t := by
  have ord (j : V.obj) (pj : sharpEMWordPoint V B w j) : V.Ordinal j ∧ V.mem γ j :=
    ⟨(h.points _ pj).1,(h.points _ pj).2.1⟩
  obtain ⟨v,ov,wv,take⟩ := sharp_actual_em_tuple_extract ord h.blocks
  obtain ⟨u,K,d,X,large,ctx⟩ := h.context pi ob ov wv L
  obtain ⟨_,bk,uk,_⟩ := sharp_actual_em_history_mark h.mark ctx.height
    (ctx.height.1 _ ctx.anchor _ (ord _ pi).2) ctx.level
  refine ⟨v,u,K,d,X,ov,wv,large,ctx,bk,uk,?_⟩
  intro j U O C E S uj slice cut x y xx yx n k nw kn
  obtain ⟨s,t,sx,ty,other,hst⟩ := ctx.sections _ _ xx yx
  obtain ⟨ls,lt,agree⟩ := hst j U O C E S uj slice cut
  obtain ⟨l,lm,lk,inc⟩ := take n k nw kn
  obtain ⟨a,g,la,lg,ak,gk,rest,read⟩ :=
    sharp_actual_em_tuple_reindex_step ls lt agree lm inc nw kn lk other
  exact ⟨a,g,la,lg,ak.trans sx,gk.trans ty,rest,read⟩

end IU13B2.Dyadic.InternalTree.Loom
