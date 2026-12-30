import RelayLimitRelationProjectNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_limit_atomic_tail {n L J T C B i K G b U V W Y p q : M.obj} {c : Prop}
    (mount : ActualLimitMount M L J T C B) (lm : M.Map L M.omega U)
    (km : M.Map K M.omega V) (gm : M.Map G M.omega W)
    (code : ∀ k, M.mem k M.omega → codes M n (M.app L k) (M.app K k))
    (ct : codes M n T Y) (iw : M.mem i M.omega) (pw : M.mem p n) (qw : M.mem q n)
    (sources : ∀ k, M.mem k M.omega → atom M (M.app K k) (M.app G k) p q c)
    (target : atom M Y b p q c) :
    LimitRelationTail M M.omega i n L K G B T (M.app G i) b := by
  refine ⟨?_,(gm.2 _ iw).2,?_⟩
  · intro k l X X' S S' a a' kw lw _ _ kx lx ks ls ka la
    rw [← map_at lm kx,← map_at lm lx,← map_at km ks,← map_at km ls,← map_at gm ka,← map_at gm la]
    apply (least_comparison_code_iff (code _ kw) (code _ lw)).mpr
    intro H h
    by_cases c' : c
    · exact h.atoms _ _ pw qw _ _ (.inl ⟨(propext (iff_true_intro c')) ▸ sources _ kw,(propext (iff_true_intro c')) ▸ sources _ lw⟩)
    · exact h.atoms _ _ pw qw _ _ (.inr ⟨(propext (iff_false_intro c')) ▸ sources _ kw,
        (propext (iff_false_intro c')) ▸ sources _ lw⟩)
  · intro k S D e s t kw ik ks kd be ss tm st
    let _ := ik
    rw [← map_at km ks] at ss
    rw [← map_at gm kd]
    rw [← map_at mount.maps be] at st
    have sm := (code _ kw _).mp ss
    have bm := (mount.stage _ kw).1.map
    have val j (jj : M.mem j n) : M.app t j = M.app (M.app B k) (M.app s j) := by
      obtain ⟨x,y,jx,xy,jy⟩ := st _ jj
      rw [map_at tm jy,map_at sm jx,map_at bm xy]
    have see := (mount.stage _ kw).2 _ _ _ _ (bm.2 _ (sm.2 _ pw).1).2 (bm.2 _ (sm.2 _ qw).1).2
    rw [sources _ kw s,target t,val _ pw,val _ qw]
    simp only [ss,(ct _).mpr tm,true_and,see.1,see.2]

theorem actual_limit_negate_tail {n L T B i K G G' a b b' U V W W' Y : M.obj}
    (lm : M.Map L M.omega U)
    (km : M.Map K M.omega V) (gm : M.Map G M.omega W) (gm' : M.Map G' M.omega W')
    (code : ∀ j, M.mem j M.omega → codes M n (M.app L j) (M.app K j))
    (ct : codes M n T Y) (iw : M.mem i M.omega)
    (h : LimitRelationTail M M.omega i n L K G B T a b)
    (cp : ∀ j, M.mem j M.omega → IU13B1.Large.minus M (M.app K j) (M.app G j) (M.app G' j))
    (tp : IU13B1.Large.minus M Y b b') :
    LimitRelationTail M M.omega i n L K G' B T (M.app G' i) b' := by
  refine ⟨?_,(gm'.2 _ iw).2,?_⟩
  · intro j k X Y' S D u v jw kw ij jk jX kY jS kD ju kv
    rw [← map_at lm jX,← map_at lm kY,← map_at km jS,← map_at km kD,← map_at gm' ju,← map_at gm' kv]
    apply (least_comparison_code_iff (code _ jw) (code _ kw)).mpr
    intro H cl
    exact cl.neg _ _ (limit_tail_coherent_reads lm km gm code h.1 jw kw ij jk _ cl) _ _ (cp _ jw) (cp _ kw)
  · intro j S D e s t jw ij jS jD je ss tm corr
    rw [← map_at gm' jD,cp _ jw s,tp t]
    have old := h.2.2 j S _ e s t jw ij jS (gm.2 _ jw).2 je ss tm corr
    rw [← map_at km jS] at ss
    simp only [old,ss,(ct _).mpr tm,true_and]

theorem actual_limit_meet_tail {n L T B i K G H G' a b a₂ b₂ b' U V W W₂ W' : M.obj}
    (lm : M.Map L M.omega U) (km : M.Map K M.omega V) (gm : M.Map G M.omega W)
    (hm : M.Map H M.omega W₂) (gm' : M.Map G' M.omega W')
    (code : ∀ j, M.mem j M.omega → codes M n (M.app L j) (M.app K j))
    (iw : M.mem i M.omega)
    (h : LimitRelationTail M M.omega i n L K G B T a b)
    (h₂ : LimitRelationTail M M.omega i n L K H B T a₂ b₂)
    (cp : ∀ j, M.mem j M.omega → IU13B1.Large.meet M (M.app G j) (M.app H j) (M.app G' j))
    (tp : IU13B1.Large.meet M b b₂ b') :
    LimitRelationTail M M.omega i n L K G' B T (M.app G' i) b' := by
  refine ⟨?_,(gm'.2 _ iw).2,?_⟩
  · intro j k X Y' S D u v jw kw ij jk jX kY jS kD ju kv
    rw [← map_at lm jX,← map_at lm kY,← map_at km jS,← map_at km kD,← map_at gm' ju,← map_at gm' kv]
    apply (least_comparison_code_iff (code _ jw) (code _ kw)).mpr
    intro L cl
    exact cl.conj _ _ _ _ (limit_tail_coherent_reads lm km gm code h.1 jw kw ij jk _ cl)
      (limit_tail_coherent_reads lm km hm code h₂.1 jw kw ij jk _ cl) _ _ (cp _ jw) (cp _ kw)
  · intro j S D e s t jw ij jS jD je ss tm corr
    rw [← map_at gm' jD,cp _ jw s,tp t]
    exact and_congr (h.2.2 j _ _ _ s t jw ij jS (gm.2 _ jw).2 je ss tm corr)
      (h₂.2.2 j _ _ _ s t jw ij jS (hm.2 _ jw).2 je ss tm corr)

end IU13B2.Dyadic.InternalTree.Loom
