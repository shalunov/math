import IU13BEmbRanks

/-! Pointwise fixation below κ, proved by internal Foundation.
No external transfinite induction on the ordinals of M is used. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {θ H k Y j a b x R : M.obj}

namespace Emb

def Fixed (M : ZFCModel.{u}) (H j a : M.obj) :=
  M.app j (M.app H a) = M.app H a ∧
    ∀ z, M.mem z (M.app H a) → M.app j z = z

theorem step_fixed (v : levels M θ H) (o : M.Ordinal θ)
    (ik : M.InfiniteCard k) (l : M.mem k (M.succ θ))
    (h : Elementary M (M.app H θ) Y j) (ty : M.isTrans Y)
    (fix : ∀ i, M.mem i k → M.app j i = i)
    (p : M.mem a k) (ih : ∀ b, M.mem b a → Fixed M H j b) :
    Fixed M H j a := by
  have tx := v.trans o (at_top _ _)
  have la := below_top (below_le o l p)
  have incl := v.sub_top o la
  have W := level_mem v (at_top _ _) (below_le o l p)
  have ma := v.ordinals o (at_top _ _) _ (below_le o l p)
  have low : ∀ z, M.mem z (M.app H a) → M.app j z = z := by
    intro z mz
    obtain ⟨b,hb,s⟩ := (v.2 _ la _).mp mz
    exact h.fix_sub tx ty (incl _ mz) (incl _ (level_mem v la hb)) s (ih b hb).1 (ih b hb).2
  obtain ⟨F,mf,entry⟩ := earlier_graph v o ik l p
  have cover (u) (mu : M.mem u (M.app H a)) :
      ∃ i, M.mem i a ∧ ∀ w, M.atPair F i w → M.sub u w := by
    obtain ⟨b,hb,s⟩ := (v.2 _ la _).mp mu
    exact ⟨b,hb,fun w e => by rwa [(entry b hb w).mp e]⟩
  refine ⟨M.laws.ext _ _ (fun z => ?_),low⟩
  constructor
  · intro mz
    obtain ⟨b,hb,q⟩ := lift_cover h tx ty W ma mf (fix _ p)
      (fun i ia => fix _ (ik.1.1.1 _ p i ia)) cover mz
    have s := q _ ((entry b hb _).mpr rfl)
    rw [(ih b hb).1] at s
    exact (v.2 _ la _).mpr ⟨b,hb,s⟩
  · intro mz
    have t := (h.mem_iff (incl _ mz) W).mpr mz
    rwa [low z mz] at t

theorem fixed_below (v : levels M θ H) (o : M.Ordinal θ)
    (ik : M.InfiniteCard k) (l : M.mem k (M.succ θ))
    (h : Elementary M (M.app H θ) Y j) (ty : M.isTrans Y)
    (fix : ∀ i, M.mem i k → M.app j i = i)
    (p : M.mem a k) : Fixed M H j a := by
  obtain ⟨D,cut⟩ := M.cut k (push H (M.env j))
    (fun s => ∃ A, M.atPair (s 1) (s 0) A ∧
      ¬ (M.atPair (s 2) A A ∧ ∀ z, M.mem z A → M.atPair (s 2) z z)) (by int16410)
  change ∀ i, M.mem i D ↔ M.mem i k ∧ ∃ A, M.atPair H i A ∧
    ¬ (M.atPair j A A ∧ ∀ z, M.mem z A → M.atPair j z z) at cut
  obtain ⟨B,hm⟩ := v.1
  have bad (i : M.obj) : M.mem i D ↔ M.mem i k ∧ ¬Fixed M H j i := by
    rw [cut]
    apply and_congr_right
    intro iK
    have li := below_le o l iK
    have w := level_mem v (at_top _ _) li
    constructor
    · rintro ⟨A,hA,ne⟩ q
      rw [← map_at hm hA] at ne
      apply ne
      constructor
      · have u := (h.1.2 _ w).2
        rwa [q.1] at u
      · intro z mz
        have u := (h.1.2 _ (v.sub_top o (below_top li) _ mz)).2
        rwa [q.2 _ mz] at u
    · intro ne
      exact ⟨_,(hm.2 _ (below_top li)).2,fun q =>
        ne ⟨map_at h.1 q.1,fun z mz => map_at h.1 (q.2 z mz)⟩⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨b,hb,least⟩ := M.laws.foundation D (nonempty_set ((bad _).mpr ⟨p,fail⟩))
  obtain ⟨bk,n⟩ := (bad b).mp hb
  apply n
  exact step_fixed v o ik l h ty fix bk fun i ib =>
    Classical.byContradiction fun e => least i ib ((bad i).mpr ⟨ik.1.1.1 _ bk _ ib,e⟩)

end Emb

theorem Elementary.fix_level (h : Elementary M (M.app H θ) Y j)
    (v : levels M θ H) (o : M.Ordinal θ)
    (ik : M.InfiniteCard k) (l : M.mem k (M.succ θ)) (ty : M.isTrans Y)
    (fix : ∀ i, M.mem i k → M.app j i = i)
    (hx : M.mem x (M.app H k)) : M.app j x = x := by
  obtain ⟨b,bk,s⟩ := (v.2 _ l _).mp hx
  have f := Emb.fixed_below v o ik l h ty fix bk
  exact h.fix_sub (v.trans o (at_top _ _)) ty (v.sub_top o l _ hx)
    (v.sub_top o l _ (Emb.level_mem v l bk)) s f.1 f.2

theorem Elementary.fix_relation (h : Elementary M (M.app H θ) Y j)
    (v : levels M θ H) (o : M.Ordinal θ)
    (ik : M.InfiniteCard k) (l : M.mem k (M.succ θ)) (ty : M.isTrans Y)
    (fix : ∀ i, M.mem i k → M.app j i = i)
    (p : M.mem a k)
    (s : ∀ t, M.mem t R → ∃ x y, M.mem x a ∧ M.mem y a ∧ t = M.ordered x y) :
    M.mem R (M.app H θ) ∧ M.app j R = R := by
  have m := Emb.small_relation v o ik l p s
  exact ⟨v.sub_top o l _ m,h.fix_level v o ik l ty fix m⟩

end IU13B1.Large
