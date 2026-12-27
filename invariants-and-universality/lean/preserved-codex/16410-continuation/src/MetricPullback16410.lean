import SmallTables16410
/-! A normalized presentation of any group fitting in a stage.
Only the tested rational graph is retained. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
namespace IU16410.Stage
open ZFCModel DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M} {d e f t k : M.obj}

theorem pullback (m : BiMetric G t d) (h : Embedding H G f)
    (read : ∀ x y, M.mem x H.carrier → M.mem y H.carrier → ∀ q : Radius M,
      q.small e x y ↔ q.small d (M.app f x) (M.app f y)) :
    RawBiPseudo M H.carrier H.mul e M.omega M.empty M.one ∧
      CutSeparates M H.carrier e M.omega M.empty M.one := by
  have a (x) (u : M.mem x H.carrier) := (h.1.1.2 _ u).1
  have z {x y} (u : M.mem x H.carrier) (v : M.mem y H.carrier) (q : Radius M) :=
    (cut_test_iff q e x y).trans (read x y u v q)
  have l {x y v} (u : M.mem x H.carrier) (b : M.mem y H.carrier)
      (p : MulValues M H.mul x y v) :
      M.mem v H.carrier ∧ M.app f v=G.prod (M.app f x) (M.app f y) := by
    rw [←(mul_values_iff H u b).mp p]
    exact ⟨SINMetric.product_mem H u b,h.1.2.2 x y u b⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x y u v
    obtain ⟨q,p⟩ := m.finite _ _ (a x u) (a y v)
    exact ⟨_,_,radius_valid q,(z u v q).mpr p⟩
  · intro x y _ _ _ _ u v q r le p
    exact (z u v (actual_radius r)).mpr
      (m.upper _ _ (a x u) (a y v) (actual_radius q) _ le ((z u v _).mp p))
  · intro x y _ _ u v q p
    obtain ⟨r,b,n,s⟩ := m.rounded _ _ (a x u) (a y v) (actual_radius q)
      ((z u v (actual_radius q)).mp p)
    exact ⟨_,_,radius_valid r,b,n,(z u v r).mpr s⟩
  · intro x _ _ u q
    exact (z u u (actual_radius q)).mpr (m.diag _ (a x u) _)
  · intro x y _ _ u v q p
    exact (z v u (actual_radius q)).mpr
      (m.symm _ _ (a x u) (a y v) _ ((z u v (actual_radius q)).mp p))
  · intro x y w _ _ _ _ _ _ u v b q r s add p o
    exact (z u b (actual_radius s)).mpr (m.triangle _ _ _ (a x u) (a y v) (a w b)
      (actual_radius q) (actual_radius r) _ add ((z u v (actual_radius q)).mp p)
        ((z v b (actual_radius r)).mp o))
  · intro w x y _ _ _ _ b u v p r q
    obtain ⟨i,j⟩ := l b u p
    obtain ⟨i',j'⟩ := l b v r
    refine (z u v (actual_radius q)).trans (Iff.trans ?_ (z i i' (actual_radius q)).symm)
    rw [j,j']
    exact m.left _ _ _ (a w b) (a x u) (a y v) _
  · intro w x y _ _ _ _ b u v p r q
    obtain ⟨i,j⟩ := l u b p
    obtain ⟨i',j'⟩ := l v b r
    refine (z u v (actual_radius q)).trans (Iff.trans ?_ (z i i' (actual_radius q)).symm)
    rw [j,j']
    exact m.right _ _ _ (a w b) (a x u) (a y v) _
  · intro x y u v n
    obtain ⟨q,r,b,j⟩ := m.separates _ _ (a x u) (a y v) (fun g => n (h.2 x y u v g))
    exact ⟨_,_,_,_,radius_valid q,radius_valid r,b,fun p => j ((z u v r).mp p)⟩

theorem normalized (m : BiMetric G t d) (h : M.AtMost G.carrier k) (hk : M.InfiniteCard k) :
    ∃ (H : GroupCode M) (e : M.obj), M.sub H.carrier k ∧ M.mem e (tower M 5 k) ∧
      Isometric G H d e ∧ RawBiPseudo M H.carrier H.mul e M.omega M.empty M.one ∧
      CutSeparates M H.carrier e M.omega M.empty M.one := by
  obtain ⟨H,f,e,s,a,o,eq⟩ := relabel_metric G (d := d) h
  obtain ⟨g,b,j,_,r⟩ := inverse a.1.1 a.2 o
  have em : Embedding H G g := by
    refine ⟨⟨b,?_,?_⟩,j⟩
    · rw [←a.1.2.1];exact r G.id G.unit_mem
    · intro x y u v
      obtain ⟨i,p,rfl⟩ := o x u
      obtain ⟨l,w,rfl⟩ := o y v
      rw [←a.1.2.2 i l p w,r _ (SINMetric.product_mem G p w),r i p,r l w]
  obtain ⟨e',z⟩ := M.defineSet (tower M 4 k) (fun x => M.mem x e) (by stage16410)
  have y (x y) (u : M.mem x G.carrier) (v : M.mem y G.carrier) (q : Radius M) :
      q.small d x y ↔ q.small e' (M.app f x) (M.app f y) := by
    apply (eq x y u v q).trans
    have base : M.mem (M.ordered (M.ordered (M.app f x) (M.app f y))
        (M.ordered q.num q.den)) (tower M 4 k) :=
      ordered_up (n := 2) (ordered_up (n := 0) (s _ (a.1.1.2 _ u).1) (s _ (a.1.1.2 _ v).1))
        (ordered_up (n := 0) (inf_sub hk _ q.numNat) (inf_sub hk _ q.denNat))
    exact ⟨fun l => (z _).mpr ⟨base,l⟩,fun l => ((z _).mp l).2⟩
  refine ⟨H,e',s,(M.laws.power_spec _ _).mpr (fun _ u => ((z _).mp u).1),
    ⟨f,a.1,y⟩,pullback m em ?_⟩
  intro x y' u v q
  obtain ⟨i,p,rfl⟩ := o x u
  obtain ⟨l,w,rfl⟩ := o y' v
  rw [r _ p,r _ w]
  exact (y i l p w q).symm

end IU16410.Stage
