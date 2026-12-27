import IU13BWOrdinals

/-! No low-rank domain supports a cofinal map into the critical cardinal.
The universal test below permits new entries in an image graph. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {δ κ V H θ j N A B f l : M.obj}

def High (M : ZFCModel.{0}) (X κ A f : M.obj) :=
  ∀ x, M.mem x X → M.mem x κ → ∃ i, M.mem i X ∧ M.mem i A ∧
    ∀ z, M.mem z X → Emb.Link M X f i z → ¬M.mem z x

theorem high_formula (M : ZFCModel.{0}) :
    Emb.Adm M (fun X v => High M X (v 0) (v 1) (v 2)) := by
  have p := ((Emb.dLink M).imp (Emb.member M 5 3).neg).all 5
  exact ((Emb.member M 3 0).imp (((Emb.member M 4 1).and p).some 4)).all 3

theorem critical_bound (v : levels M θ H) (o : M.Ordinal θ)
    (c : M.InfiniteCard κ) (k : M.mem κ θ)
    (n : M.isTrans N) (e : Elementary M (M.app H θ) N j)
    (fix : ∀ i, M.mem i κ → M.app j i = i) (move : M.mem κ (M.app j κ))
    (a : M.mem A (M.app H κ)) (m : M.Map f A κ) (t : M.mem f (M.app H θ)) :
    ∃ b, M.mem b κ ∧ ∀ i, M.mem i A → M.mem (M.app f i) b := by
  have tx := v.trans o (at_top _ _)
  have mk := v.ordinals o (at_top _ _) _ k
  have ma := v.sub_top o (below_top k) _ a
  have low {x} (m : M.mem x (M.app H κ)) := e.fix_level v o c (below_top k) n fix m
  apply Classical.byContradiction
  intro bad
  have p : High M (M.app H θ) κ A f := by
    intro x _ hx
    apply Classical.byContradiction
    intro no
    refine bad ⟨x,hx,?_⟩
    intro i hi
    have mi := tx _ ma _ hi
    apply Classical.byContradiction
    intro nz
    apply no
    refine ⟨i,mi,hi,fun z mz b => ?_⟩
    rwa [← map_at m ((Emb.link_iff tx t mi mz).mp b)]
  have q : High M N (M.app j κ) (M.app j A) (M.app j f) :=
    (e.transfer3 (high_formula M) mk ma t).mp p
  rw [low a] at q
  obtain ⟨i,mi,ia,r⟩ := q _ (n _ (e.1.2 _ mk).1 _ move) move
  obtain ⟨z,l⟩ := m.2 _ ia
  have h := e.atPair tx n t l
  rw [low (v.trans o (below_top k) _ a _ ia),fix _ z] at h
  have y := n _ (n _ (e.1.2 _ mk).1 _ move) _ z
  exact r _ y ((Emb.link_iff n (e.1.2 _ t).1 mi y).mpr h) z

theorem StrongBelow.bounds (s : StrongBelow M δ B κ) (d : Inaccessible M δ)
    (v : levels M δ V) (c : M.InfiniteCard κ) (k : M.mem κ δ)
    (a : M.mem A (M.app V κ)) (m : M.Map f A κ) :
    ∃ b, M.mem b κ ∧ ∀ i, M.mem i A → M.mem (M.app f i) b := by
  obtain ⟨l,ld,kl⟩ := larger ⟨d.1,.inr d.2.1⟩ k
  obtain ⟨θ,o,_,room,height⟩ :=
    SmallNames.sufficient_height (next_ordinal d.1.1) (at_top _ _) f
  have t := room.first o
  obtain ⟨H,N,j,h,n,e,_,mk,fix,p,_,_⟩ := s l kl ld θ o t
  rw [← h.agree v o (below_top t) (below_top k)] at a
  exact critical_bound h o c (o.1 _ t _ k) n e fix (e.map_trans n mk c.1.1.1 _ p _ kl)
    a m (height _ h)

end IU13B1.Large
