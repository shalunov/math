import RelayInternalMostowskiNative
import RelayActualRankStageNative
import RelayLimitDescendingWitnessNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

theorem ranked_attempt_collapse
    {R μ θ H T G : M.obj} (o : M.Ordinal θ) (h : levels M θ H)
    (c : CollapseCode M R μ R T G) (bounded : M.sub T (M.app H θ)) :
    ∃ f, M.Map f R (M.succ θ) ∧
      ∀ x y, M.mem x R → M.mem y R → M.atPair μ x y →
        M.mem (M.app f x) (M.app f y) := by
  have gm := c.2.1.map
  obtain ⟨B,hm⟩ := h.1
  have rk (x : M.obj) (xT : M.mem x T) :
      ∃ i, M.mem i (M.succ θ) ∧ FirstLevel M H x i := by
    obtain ⟨D,dd⟩ := M.cut (M.succ θ) (push H (M.env x))
      (fun q => ∃ t, M.atPair (q 1) (q 0) t ∧ M.mem (q 2) t) (by sets16410)
    change ∀ i, M.mem i D ↔ M.mem i (M.succ θ) ∧ ∃ t, M.atPair H i t ∧ M.mem x t at dd
    obtain ⟨i,ii,imin⟩ := M.laws.foundation D (nonempty_set ((dd _).mpr
      ⟨at_top _ _,_,(hm.2 _ (at_top _ _)).2,bounded _ xT⟩))
    obtain ⟨iθ,t,it,xt⟩ := (dd _).mp ii
    refine ⟨i,iθ,(map_at hm it) ▸ xt,?_⟩
    intro j ji jm
    have jθ := below_top (below_le o iθ ji)
    exact imin _ ji ((dd _).mpr ⟨jθ,_,(hm.2 _ jθ).2,jm⟩)
  have eq {x a b : M.obj} (aa : M.mem a (M.succ θ)) (bb : M.mem b (M.succ θ))
      (ra : FirstLevel M H x a) (rb : FirstLevel M H x b) : a = b := by
    rcases ord_compare (ordinal_le o aa) (ordinal_le o bb) with sub|lt
    · rcases ord_compare (ordinal_le o bb) (ordinal_le o aa) with sup|gt
      · exact M.laws.ext _ _ (fun i => ⟨sup i,sub i⟩)
      · exact (ra.2 _ gt rb.1).elim
    · exact (rb.2 _ lt ra.1).elim
  obtain ⟨f,r⟩ := M.relate R (M.succ θ) (push G (M.env H))
    (fun q => ∃ u, M.atPair (q 2) (q 0) u ∧
      (∃ A, M.atPair (q 3) (q 1) A ∧ M.mem u A) ∧
      ¬ ∃ b B, M.mem b (q 1) ∧ M.atPair (q 3) b B ∧ M.mem u B)
    (by sets16410)
  have simpR x i (xx : M.mem x R) (ii : M.mem i (M.succ θ)) :
      (∃ u, M.atPair G x u ∧ (∃ A, M.atPair H i A ∧ M.mem u A) ∧
        ¬ ∃ b B, M.mem b i ∧ M.atPair H b B ∧ M.mem u B) ↔ FirstLevel M H (M.app G x) i := by
    constructor
    · rintro ⟨u,xu,⟨A,iA,uA⟩,neg⟩
      rw [← map_at gm xu,← map_at hm iA] at uA
      refine ⟨uA,?_⟩
      intro j ji uj
      exact neg ⟨j,_,ji,(hm.2 _ (below_top (below_le o ii ji))).2,(map_at gm xu) ▸ uj⟩
    · intro b
      refine ⟨_,(gm.2 _ xx).2,⟨_,(hm.2 _ ii).2,b.1⟩,?_⟩
      rintro ⟨j,B,ji,jB,uB⟩
      exact b.2 _ ji ((map_at hm jB) ▸ uB)
  change M.Rel R (M.succ θ) f (fun x i => ∃ u, M.atPair G x u ∧
    (∃ A, M.atPair H i A ∧ M.mem u A) ∧
    ¬ ∃ b B, M.mem b i ∧ M.atPair H b B ∧ M.mem u B) at r
  obtain ⟨fm,reads⟩ := r.map (by
    intro x xx
    obtain ⟨i,ii,hi⟩ := rk _ (gm.2 _ xx).1
    exact ⟨i,ii,(simpR _ _ xx ii).mpr hi,
      fun j jj hj => eq jj ii ((simpR _ _ xx jj).mp hj) hi⟩)
  refine ⟨f,fm,?_⟩
  intro x y xx yy xy
  have xy' := (c.2.2.2 _ _ (gm.2 _ yy).2 _).mpr ⟨x,xx,xy,(gm.2 _ xx).2⟩
  have rx := (simpR _ _ xx (fm.2 _ xx).1).mp (reads _ xx)
  have ry := (simpR _ _ yy (fm.2 _ yy).1).mp (reads _ yy)
  obtain ⟨b,by',ab⟩ := (h.2 _ (fm.2 _ yy).1 _).mp ry.1
  have xb := ab _ xy'
  rcases ord_compare (ordinal_le o (fm.2 _ xx).1)
      (ordinal_le o (below_top (below_le o (fm.2 _ yy).1 by'))) with sub|lt
  ·
      rcases ord_compare (ordinal_le o (below_top (below_le o (fm.2 _ yy).1 by')))
          (ordinal_le o (fm.2 _ xx).1) with sup|gt
      · have eq' := M.laws.ext _ _ (fun z => ⟨sub z,sup z⟩)
        exact eq'.symm ▸ by'
      · exact (rx.2 _ gt xb).elim
  · exact (ordinal_le o (fm.2 _ yy).1).1 _ by' _ lt

end IU13B2.Dyadic.InternalTree.Loom
