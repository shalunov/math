import GraphHorizontal1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

variable {L N L' N' : ZFSet.{u}}

include B v in
theorem tests_wide (r : Ranked M D) (h : Tests M a D X L N)
    (k : Ranked M Y) (lm : L' ∈ M) (nm : N' ∈ M)
    (large : BoundedRows M b D Y L') (small : BoundedRows M a D Y N')
    (safe : ∀ i ∈ D, ∀ z ∈ Y, pair i z ∈ L' → pair i z ∈ N' → False)
    (diff : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → Dispute X L N p q ∨ Dispute Y L' N' p q) :
    Below M D b := by
  have s := (v.steps B).2.1
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  have a := B.omega_square
  have j : Ranked M (TaggedCells X Y) := Ranked.sum B
    (Ranked.mul B (a.rank (singleton_in B.space z) (B.singleton_bound a z)) h.cells)
    (Ranked.mul B (a.rank (singleton_in B.space o) (B.singleton_bound a o)) k)
  have m {F H} (f : F ∈ M) (g : H ∈ M) : Joint M D X Y F H ∈ M := B.rel r.1 j.1 (by internal_def)
  refine Wide.bound B s ⟨j,r,m h.bans lm,m h.signs nm,
    joint_rows B (s.square B) (h.large.up B s) large,
    joint_rows B s.base (h.small.up B (v.steps B).1) small,?_,?_⟩
    (s.next.2.1.1.1 _ s.next.1 _ v.first.2.1.1)
  · intro p i x y l n
    rcases tagged_cases y with ⟨x,b,rfl⟩|⟨x,b,rfl⟩
    · exact h.safe p i x b (joint_l l) (joint_l n)
    exact safe p i x b (joint_r l) (joint_r n)
  intro p i q t n
  rcases diff _ i _ t n with ⟨x,u,w,d⟩|⟨x,u,w,d⟩
  · have a := B.transitive h.cells.1 u
    exact ⟨_,tagged_l u,rel_mem.mpr ⟨i,tagged_l u,x,a,.inl ⟨rfl,w⟩⟩,
      rel_mem.mpr ⟨t,tagged_l u,x,a,.inl ⟨rfl,d⟩⟩⟩
  have a := B.transitive k.1 u
  exact ⟨_,tagged_r u,rel_mem.mpr ⟨i,tagged_r u,x,a,.inr ⟨rfl,w⟩⟩,
    rel_mem.mpr ⟨t,tagged_r u,x,a,.inr ⟨rfl,d⟩⟩⟩

include B v s in
theorem panel_bound (r : Ranked M D) (h : PanelFamily C D) (u : AntichainIn C.graph D) :
    Below M D b := by
  have k := v.steps B
  have d := k.2.2.square B
  obtain ⟨_,_,_,g,n⟩ := panel_separate B v s r.1 h u
  obtain ⟨_,fm,f,y⟩ := base_map B r.1 h
  obtain ⟨V,w⟩ := palette_exists B k.2.1
  have xr : Ranked M (BlockCells c V) := Ranked.mul B
    (Ranked.mul B (d.rank B.bits (d.digits_le B)) (d.rank d.mem (B.idBound d.mem)))
    (k.2.2.base.rank w.size.1 w.size.2)
  have pm := P.locked.carrier_mem
  have em := cells_in B pm xr.1 v.second.1
  obtain ⟨l,b⟩ := block_widths B v w pm (fun _ i => (P.q.cond _).mp i)
  refine tests_wide B v r g xr (pulled_in B r.1 xr.1 fm em.2)
    (pulled_in B r.1 xr.1 fm em.1) (l.pull f) (b.pull f) ?_ ?_
  · intro p i _ _ a b
    obtain ⟨_,m,_⟩ := f.2 p i
    exact ban_excludes (rel_mem.mp (pulled_get f m b)).2.2 (rel_mem.mp (pulled_get f m a)).2.2
  intro p i q j ne
  obtain ⟨T,rfl⟩ := h _ i
  obtain ⟨U,rfl⟩ := h _ j
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨x,l,m,k⟩ := block_conflict B v w P.q ⟨T.base,T.view.base⟩ ⟨U.base,U.view.base⟩
    (n T U i j ne no)
  exact Dispute.pull B f fm (y T i) (y U j) ⟨_,l,rel_mem.mpr ⟨T.view.base,l,m⟩,
    rel_mem.mpr ⟨U.view.base,l,k⟩⟩

include B v s in
theorem graph_chain : Chain C.graph b := by
  have sz := stage_size B v C
  have r := ((v.steps B).2.2.square B).rank sz.1 sz.2
  refine ⟨r,?_⟩
  intro D dm u
  obtain ⟨_,ym,j,k,f,_⟩ := panel_antichain B v s dm u
  exact B.compose dm v.second.1 f (panel_bound B v s (Ranked.subset B r ym j.1) k j)

end IU1634.Internal
