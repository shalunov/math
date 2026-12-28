import RelayRankInitialArrowNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

theorem first_level_unique {H θ x a b : M.obj} (o : M.Ordinal θ)
    (aθ : M.mem a θ) (bθ : M.mem b θ) (ra : FirstLevel M H x a)
    (rb : FirstLevel M H x b) : a = b := by
  rcases o.2.2 _ _ aθ bθ with e|l|l
  · exact e
  · exact (rb.2 _ l ra.1).elim
  · exact (ra.2 _ l rb.1).elim

theorem first_level_exists {H θ x : M.obj}
    (h : levels M θ H) (o : M.Ordinal θ) (hi : ∃ a, M.mem a θ ∧ M.mem x (M.app H a)) :
    ∃ a, M.mem a θ ∧ FirstLevel M H x a := by
  obtain ⟨D,dd⟩ := M.cut θ (push H (M.env x))
    (fun q => ∃ B, M.atPair (q 1) (q 0) B ∧ M.mem (q 2) B) (by sets16410)
  change ∀ a, M.mem a D ↔ M.mem a θ ∧ ∃ B, M.atPair H a B ∧ M.mem x B at dd
  obtain ⟨B,hm⟩ := h.1
  have iffD a : M.mem a D ↔ M.mem a θ ∧ M.mem x (M.app H a) := by
    constructor
    · rintro l
      obtain ⟨aθ,A,f,xA⟩ := (dd _).mp l
      exact ⟨aθ,(map_at hm f).symm ▸ xA⟩
    · rintro ⟨aθ,xa⟩
      exact (dd _).mpr ⟨aθ,_,(hm.2 _ (below_top aθ)).2,xa⟩
  obtain ⟨a,aθ,xa⟩ := hi
  obtain ⟨b,bd,least⟩ := M.laws.foundation D (nonempty_set ((iffD a).mpr ⟨aθ,xa⟩))
  obtain ⟨bθ,xb⟩ := (iffD b).mp bd
  exact ⟨b,bθ,xb,fun c cb xc => least _ cb ((iffD c).mpr ⟨o.1 _ bθ _ cb,xc⟩)⟩

theorem first_level_strict_mem {H θ x y a b : M.obj} (h : levels M θ H) (o : M.Ordinal θ)
    (aθ : M.mem a θ) (bθ : M.mem b θ) (xy : M.mem x y)
    (rx : FirstLevel M H x a) (ry : FirstLevel M H y b) : M.mem a b := by
  obtain ⟨c,cb,yc⟩ := (h.2 _ (below_top bθ) _).mp ry.1
  have xc := yc _ xy
  have cθ := o.1 _ bθ _ cb
  rcases o.2.2 _ _ aθ cθ with e|lt|lt
  · rwa [e]
  · exact (ord_mem o bθ).1 _ cb _ lt
  · exact (rx.2 _ lt xc).elim

theorem actual_rank_trace {L J H θ K Y A : M.obj}
    (_d : ActualElementaryDiagram M L J) (h : levels M θ H) (o : M.Ordinal θ)
    (_km : M.Map K M.omega M.omega) (ym : M.Map Y M.omega A)
    (_loc : ∀ n, M.mem n M.omega → M.mem (M.app Y n) (M.app L (M.app K n)))
    (_inc : ∀ n, M.mem n M.omega → M.mem (M.app K n) (M.app K (M.succ n)))
    (desc : ∀ n f, M.mem n M.omega → StageArrow M J (M.app K n) (M.app K (M.succ n)) f →
      M.mem (M.app Y (M.succ n)) (M.app f (M.app Y n)))
    (bounded : ∀ n, M.mem n M.omega →
      ∃ a, M.mem a θ ∧ M.mem (M.app Y n) (M.app H a))
    (preserve : ∀ n f a, M.mem n M.omega → StageArrow M J (M.app K n) (M.app K (M.succ n)) f →
      M.mem a θ → FirstLevel M H (M.app Y n) a →
      M.mem (M.app f a) θ ∧ FirstLevel M H (M.app f (M.app Y n)) (M.app f a)) :
    ∃ R, M.Map R M.omega θ ∧
      (∀ n, M.mem n M.omega → FirstLevel M H (M.app Y n) (M.app R n)) ∧
      (∀ n f, M.mem n M.omega → StageArrow M J (M.app K n) (M.app K (M.succ n)) f →
        M.mem (M.app R (M.succ n)) (M.app f (M.app R n))) := by
  obtain ⟨D,dr⟩ := M.relate M.omega θ (push Y (M.env H))
    (fun q => ∃ x B, M.atPair (q 2) (q 0) x ∧ M.atPair (q 3) (q 1) B ∧ M.mem x B ∧
      ¬ ∃ b C, M.mem b (q 1) ∧ M.atPair (q 3) b C ∧ M.mem x C) (by sets16410)
  change M.Rel M.omega θ D (fun n a => ∃ x B, M.atPair Y n x ∧ M.atPair H a B ∧ M.mem x B ∧
    ¬ ∃ b C, M.mem b a ∧ M.atPair H b C ∧ M.mem x C) at dr
  obtain ⟨B,hm⟩ := h.1
  have rankIff n a (nw : M.mem n M.omega) (aθ : M.mem a θ) :
      (∃ x B, M.atPair Y n x ∧ M.atPair H a B ∧ M.mem x B ∧
      ¬ ∃ b C, M.mem b a ∧ M.atPair H b C ∧ M.mem x C) ↔
      FirstLevel M H (M.app Y n) a := by
    constructor
    · rintro ⟨x,B,fx,hb,xb,least⟩
      rw [← map_at ym fx,← map_at hm hb] at xb
      refine ⟨xb,?_⟩
      intro b ba xx
      exact least ⟨b,_,ba,(hm.2 _ (below_top (o.1 _ aθ _ ba))).2,(map_at ym fx) ▸ xx⟩
    · rintro ⟨xa,least⟩
      refine ⟨_,_,(ym.2 _ nw).2,(hm.2 _ (below_top aθ)).2,xa,?_⟩
      rintro ⟨b,C,ba,hc,xc⟩
      exact least _ ba ((map_at hm hc).symm ▸ xc)
  obtain ⟨rm,rr⟩ := dr.map (by
    intro n nw
    obtain ⟨a,aθ,ra⟩ := first_level_exists h o (bounded _ nw)
    exact ⟨a,aθ,(rankIff _ _ nw aθ).mpr ra,
      fun b bθ p => (first_level_unique o aθ bθ ra ((rankIff _ _ nw bθ).mp p)).symm⟩)
  have read n (nw : M.mem n M.omega) := (rankIff n _ nw (rm.2 _ nw).1).mp (rr _ nw)
  refine ⟨D,rm,read,?_⟩
  intro n f nw ff
  have sw := M.laws.infinity.1.2 _ nw
  obtain ⟨fa,fr⟩ := preserve n f _ nw ff (rm.2 _ nw).1 (read _ nw)
  exact first_level_strict_mem h o (rm.2 _ sw).1 fa (desc _ _ nw ff) (read _ sw) fr

end IU13B2.Dyadic.InternalTree.Loom
