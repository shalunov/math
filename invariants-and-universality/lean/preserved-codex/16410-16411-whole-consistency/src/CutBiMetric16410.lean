import CutTopology16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

theorem cut_bimetric (D : MetricCuts G d) (S : SeparatedCuts G d) : ∃ t, BiMetric G t d := by
  obtain ⟨t,T⟩ := cut_opens G d
  refine ⟨t,cut_topology D T,D.finite,D.upper,D.rounded,D.diag,?_,D.symm,D.triangle,D.left,D.right,
    ?_,fun _ _ _ h k => ((T _).mp h).2 _ k⟩
  · intro x y hx hy n
    apply Classical.byContradiction
    intro no
    apply n
    apply S _ _ hx hy
    intro q
    obtain ⟨a,b,s,l⟩ := tiny q
    exact Classical.byContradiction (fun r => no ⟨a,b,s,fun h => r (D.upper _ _ hx hy _ _ l h)⟩)
  intro x hx
  obtain ⟨Q,P⟩ := M.cartesian M.omega M.omega
  obtain ⟨f,F,i⟩ := square ⟨M.omega_card,.inl rfl⟩ P
  obtain ⟨R,r⟩ := M.relate G.carrier M.omega (push x (push d (M.env f)))
    (fun s => ∃ z a, z = M.ordered (s 2) (s 0) ∧ M.atPair (s 3) z a ∧ M.atPair (s 4) a (s 1))
    (by sets16410)
  change M.Rel G.carrier M.omega R (fun y b => ∃ z a, z = M.ordered x y ∧
    M.atPair d z a ∧ M.atPair f a b) at r
  refine ⟨R,fun q => ?_⟩
  obtain ⟨V,h,_,p⟩ := cut_ball D T hx q
  have m := F.2 _ (rc_mem P q)
  refine ⟨_,V,m.1,h,p,fun y => ?_⟩
  rw [p]
  constructor
  · exact fun ⟨hy,c⟩ => (r.2 _ _ hy m.1).mpr ⟨_,_,rfl,c,m.2⟩
  intro hit
  obtain ⟨_,_,hy,_,eq⟩ := r.1 _ hit
  obtain ⟨rfl,_⟩ := ordered_inj eq
  obtain ⟨_,a,rfl,b,e⟩ := (r.2 _ _ hy m.1).mp hit
  have ae := i _ _ (pair_domain F e).1 (rc_mem P q) (map_at F e)
  subst a
  exact ⟨hy,b⟩

open IU16411

theorem lower_weight (D : BiMetric G u d) (k : M.obj) (hk : M.InfiniteCard k) (S : Spread G k d) :
    ∀ ν, M.Card ν → M.mem ν k → ¬WeightLE G u ν := by
  intro ν _ small w
  obtain ⟨E,F,q,h⟩ := S
  obtain ⟨a,b,s,l⟩ := tiny q
  obtain ⟨g,V,p⟩ := dense_by_weight D.topology w
  obtain ⟨r,R⟩ := M.relate k ν (push E (push g (push d (push a.num (M.env a.den)))))
    (fun s => ∃ x y, M.atPair (s 2) (s 0) x ∧ M.atPair (s 3) (s 1) y ∧
      CutTest M (s 4) x y (s 5) (s 6)) (by unfold CutTest; sets16410)
  change M.Rel k ν r (fun i j => ∃ x y, M.atPair E i x ∧ M.atPair g j y ∧
    CutTest M d x y a.num a.den) at R
  apply smaller hk.1 small
  apply disjoint_codes R
  · intro i hi
    obtain ⟨U,o,m,z⟩ := D.openBall a (F.2 _ hi).1
    obtain ⟨j,hj,t⟩ := p _ _ o m
    exact ⟨j,hj,_,_,(F.2 _ hi).2,(V.2 _ hj).2,(cut_test_iff a _ _ _).mpr ((z _).mp t).2⟩
  rintro i j c hi hj hc ⟨_,_,u,v,x⟩ ⟨_,_,t,w,y⟩
  rw [← map_at F u,← map_at V v] at x
  rw [← map_at F t,← map_at V w] at y
  have im := (F.2 _ hi).1
  have jm := (F.2 _ hj).1
  have cm := (V.2 _ hc).1
  exact h _ _ hi hj (D.upper _ _ im jm _ _ l (D.triangle _ _ _ im cm jm _ _ _ s
    ((cut_test_iff a _ _ _).mp x) (D.symm _ _ jm cm _ ((cut_test_iff a _ _ _).mp y))))

end IU16410.DouchaMixed
