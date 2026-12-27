import TupleMaximum16410
/-! The internal maximum metric on the restricted direct product. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace IU16410.Stage.Family
open ZFCModel DouchaRoster
variable {M : ZFCModel.{0}} {D : Family M} {S : D.Space} {d x y : M.obj}

namespace Space
def Codes (S : D.Space) (d : M.obj) :=
  ∀ x y, M.mem x S.C → M.mem y S.C → ∀ q : Radius M,
    q.small d x y ↔ ∀ p, D.Ball x y p q

theorem distance (S : D.Space) : ∃ d, S.Codes d := by
  obtain ⟨P,p⟩ := M.cartesian S.C S.C
  obtain ⟨N,n⟩ := M.cartesian M.omega M.omega
  obtain ⟨g,r⟩ := M.defineRel P N (fun z q => ∃ x y,
    z=M.ordered x y ∧ ∀ i, M.mem i D.I →
      M.atPair (cut M i) (M.ordered (M.ev x i) (M.ev y i)) q) (by stage16410)
  refine ⟨g,fun x y a b q => ?_⟩
  apply (r.2 _ _ ((p _).mpr ⟨_,_,a,b,rfl⟩) ((n _).mpr ⟨_,_,q.numNat,q.denNat,rfl⟩)).trans
  constructor
  · rintro ⟨u,v,e,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact h
  exact fun h => ⟨x,y,rfl,h⟩

theorem Codes.test (g : S.Codes d) (a : M.mem x S.C) (b : M.mem y S.C)
    (q : Radius M) :
    CutTest M d x y q.num q.den ↔ ∀ i, D.Ball x y i q :=
  (cut_test_iff q _ _ _).trans (g x y a b q)

theorem Codes.separated (g : S.Codes d) :
    CutSeparates M S.C d M.omega M.empty M.one := by
  intro x y a b ne
  have h : ∃ i, M.mem i D.I ∧ M.ev x i ≠ M.ev y i :=
    Classical.byContradiction fun no => ne (Table.ext a b fun i m =>
      Classical.byContradiction fun e => no ⟨_,m,e⟩)
  obtain ⟨i,m,diff⟩ := h
  obtain ⟨G,_,c,_,_,_,t⟩ := D.decode_at m
  obtain ⟨q,r,v,w⟩ := t.separates _ _ (Table.read_mem c m a) (Table.read_mem c m b) diff
  exact ⟨_,_,_,_,radius_valid q,radius_valid r,v,fun f => w ((g.test a b r).mp f _ m)⟩
end Space
namespace Table
variable (T : Table S)

theorem laws (g : S.Codes d) : RawBiPseudo M S.C T.mul d M.omega M.empty M.one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y a b
    obtain ⟨q,f⟩ := all_finite ((S.spec _).mp a) ((S.spec _).mp b)
    exact ⟨_,_,radius_valid q,(g.test a b q).mpr f⟩
  · intro x y _ _ _ _ a b v w l f
    exact (g.test a b (actual_radius w)).mpr (fun i =>
      ball_upper (q := actual_radius v) ((S.spec _).mp a) ((S.spec _).mp b) l
        ((g.test a b (actual_radius v)).mp f i))
  · intro x y _ _ a b v f
    obtain ⟨r,l,h,u⟩ := all_rounded ((S.spec _).mp a) ((S.spec _).mp b)
      ((g.test a b (actual_radius v)).mp f)
    exact ⟨_,_,radius_valid r,l,h,(g.test a b r).mpr u⟩
  · intro x _ _ a v
    apply (g.test a a (actual_radius v)).mpr
    intro p h
    obtain ⟨G,_,c,_,_,_,t⟩ := D.decode_at h
    exact t.diag _ (read_mem c h a) _
  · intro x y _ _ a b v f
    apply (g.test b a (actual_radius v)).mpr
    intro p h
    obtain ⟨G,_,c,_,_,_,t⟩ := D.decode_at h
    exact t.symm _ _ (read_mem c h a) (read_mem c h b) _ ((g.test a b (actual_radius v)).mp f p h)
  · intro x y z _ _ _ _ _ _ a b c q r s sum f k
    apply (g.test a c (actual_radius s)).mpr
    intro p h
    obtain ⟨G,_,u,_,_,_,t⟩ := D.decode_at h
    exact t.triangle _ _ _ (read_mem u h a) (read_mem u h b) (read_mem u h c)
      (actual_radius q) (actual_radius r) (actual_radius s) sum
      ((g.test a b (actual_radius q)).mp f p h) ((g.test b c (actual_radius r)).mp k p h)
  · intro z x y _ _ _ _ c a b u v q
    rw [←(mul_values_iff T.group c a).mp u,←(mul_values_iff T.group c b).mp v]
    refine (g.test a b (actual_radius q)).trans (Iff.trans ?_
      (g.test (T.prod_mem c a) (T.prod_mem c b) (actual_radius q)).symm)
    apply forall_congr'
    intro p
    unfold Ball
    apply forall_congr'
    intro h
    obtain ⟨G,_,w,e,_,_,t⟩ := D.decode_at h
    rw [T.read_mul w e h c a,T.read_mul w e h c b]
    exact t.left _ _ _ (read_mem w h c) (read_mem w h a) (read_mem w h b) _
  · intro z x y _ _ _ _ c a b u v q
    rw [←(mul_values_iff T.group a c).mp u,←(mul_values_iff T.group b c).mp v]
    refine (g.test a b (actual_radius q)).trans (Iff.trans ?_
      (g.test (T.prod_mem a c) (T.prod_mem b c) (actual_radius q)).symm)
    apply forall_congr'
    intro p
    unfold Ball
    apply forall_congr'
    intro h
    obtain ⟨G,_,w,e,_,_,t⟩ := D.decode_at h
    rw [T.read_mul w e h a c,T.read_mul w e h b c]
    exact t.right _ _ _ (read_mem w h c) (read_mem w h a) (read_mem w h b) _

theorem metric : ∃ t d, BiMetric T.group t d ∧ S.Codes d := by
  obtain ⟨d,g⟩ := S.distance
  obtain ⟨t,m,_⟩ := metric_topology_of_raw (G := T.group) (T.laws g) g.separated
  exact ⟨t,d,m,g⟩
end Table
end IU16410.Stage.Family
