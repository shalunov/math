import PullTests1634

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

include B v in
theorem panel_base_join (t : Locks b T.A T.R U.A U.R) (g : GridAgrees T.D T.S U.D U.S)
    (l : SharedLocks b T.D T.S U.D U.S) :
    ∃ z : P.locked.Conditions, pair z.val T.base ∈ P.locked.orderCode ∧
      pair z.val U.base ∈ P.locked.orderCode := by
  obtain ⟨w,n,m⟩ := T.form.merge B U.form v t g l (by
    rintro ⟨_,_,_,_,_,i,_⟩
    exact notMem_empty _ i)
  obtain ⟨p,q,rfl⟩ := P.last.unpack w
  exact ⟨q,((P.last.order p ⟨_,T.form.add⟩ q ⟨_,T.view.base⟩).mp n).2,
    ((P.last.order p ⟨_,U.form.add⟩ q ⟨_,U.view.base⟩).mp m).2⟩

include B v s in
theorem horizontal_panels (dm : D ∈ M) (h : PanelFamily C D) (u : AntichainIn C.graph D)
    (k : Aligned M b D) : Below M D a := by
  obtain ⟨_,_,_,w,conf⟩ := panel_separate B v s dm h u
  obtain ⟨_,fm,f,y⟩ := shadow_map B dm h
  obtain ⟨_,_,_,z,m⟩ := grid_tests B (P := P) v P.full.carrier_mem (fun _ e => e)
  obtain ⟨_,_,_,r,n⟩ := pair_tests B (P := P) v P.full.carrier_mem (fun _ e => e)
  have j := (v.steps B).1
  obtain ⟨a',p⟩ := w.combine B (j.square B) dm (z.pull B f dm fm)
  obtain ⟨e,q⟩ := a'.combine B (j.square B) dm (r.pull B f dm fm)
  have size := stage_size B v C
  have rank := ((v.steps B).2.2.square B).rank size.1 size.2
  apply e.bound B j (Ranked.subset B rank dm u.1)
  intro x i x' i' ne
  obtain ⟨T,rfl⟩ := h _ i
  obtain ⟨U,rfl⟩ := h _ i'
  have norm (T : GPanel C) (i : T.code ∈ D) : T.D ⊆ T.A := by
    obtain ⟨_,_,b,r⟩ := k.1 _ i
    rw [b.unique (T.view.shadow B)] at r
    exact (T.form.normal B).mp r
  have ct : ComparableRows b T.A T.R U.A U.R :=
    (k.2 _ i _ i').imp (fun m => below_raw (m.at_shadow (T.view.shadow B) (U.view.shadow B)))
      (fun m => below_raw (m.at_shadow (U.view.shadow B) (T.view.shadow B)))
  by_contra no
  have cl := conf T U i i' ne (fun l => no (q _ i _ i' (.inl (p _ i _ i' (.inl l)))))
  have grid : GridAgrees T.D T.S U.D U.S := by
    by_contra g
    have c := m _ _ _ _ _ _ _ _ _ _ T.form.mem U.form.mem T.form U.form g
    exact no (q _ i _ i' (.inl (p _ i _ i' (.inr (c.pull B f fm (y T i) (y U i'))))))
  have shared : SharedLocks b T.D T.S U.D U.S := by
    by_contra g
    have c := n _ _ _ _ _ _ _ _ _ _ T.form.mem U.form.mem T.form U.form (norm T i) (norm U i') ct g
    exact no (q _ i _ i' (.inr (c.pull B f fm (y T i) (y U i'))))
  rcases ct with t|t
  · obtain ⟨z,a,b⟩ := panel_base_join B v (T := T) (U := U) t grid shared
    exact cl z a b
  obtain ⟨z,a,b⟩ := panel_base_join B v (T := U) (U := T) t grid.symm shared.symm
  exact cl z b a

include B v s in
theorem graph_horizontal : Horizontals C := by
  intro D dm u t l
  obtain ⟨Y,ym,j,k,f,h⟩ := panel_antichain B v s dm u
  exact B.compose dm v.first.1 f (horizontal_panels B v s ym k j (h ⟨t,l⟩))
end IU1634.Internal
