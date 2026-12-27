import CompletionWeight16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

open IU16411
variable {T U C : GroupCode M} {E f L t A a : M.obj}

structure DensePair (G T U : GroupCode M) (d e E f : M.obj) : Prop where
  left : Hom T G E
  right : Hom T U f
  read : ∀ x y, M.mem x T.carrier → M.mem y T.carrier → ∀ q : Radius M,
    q.small d (M.app E x) (M.app E y) ↔ q.small e (M.app f x) (M.app f y)
  dense : ∀ x, M.mem x G.carrier → ∀ q : Radius M,
    ∃ y, M.mem y T.carrier ∧ q.small d x (M.app E y)

theorem dense_pair (B : BiMetric G t d) (S : DenseHull.HullSet G t A)
    (g : Hom T G E) (onto : M.Onto E T.carrier A) (j : Hom T U f)
    (p : ∀ x y, M.mem x T.carrier → M.mem y T.carrier → ∀ q : Radius M,
      q.small d (M.app E x) (M.app E y) ↔ q.small e (M.app f x) (M.app f y)) :
    DensePair G T U d e E f := by
  refine ⟨g,j,p,?_⟩
  intro x hx q
  obtain ⟨V,h,k,r⟩ := B.openBall q hx
  obtain ⟨y,hy,yv⟩ := S.dense _ _ h k
  obtain ⟨z,hz,l⟩ := onto _ hy
  exact ⟨z,hz,l.symm ▸ ((r _).mp yv).2⟩

theorem fast_net (B : DensePair G T U d e E f) (P : M.Product M.omega M.omega Q)
    (hx : M.mem x G.carrier) :
    ∃ a, M.Map a Q T.carrier ∧ ∀ q : Radius M, q.small d x (M.app E (atR a q)) := by
  obtain ⟨p,J⟩ := M.relate Q T.carrier
    (push M.omega (push M.empty (push E (push d (M.env x)))))
    (fun s => ∀ i j y, s 0 = M.ordered i j → IsRadius M (s 2) (s 3) i j →
      M.atPair (s 4) (s 1) y → CutTest M (s 5) (s 6) y i j)
    (by unfold IsRadius CutTest; sets16410)
  change M.Rel Q T.carrier p (fun l z => ∀ i j y, l = M.ordered i j →
    IsRadius M M.omega M.empty i j → M.atPair E z y → CutTest M d x y i j) at J
  obtain ⟨a,F,h⟩ := select J (fun l hl => by
    by_cases v : ∃ q : Radius M, l = rc q
    · obtain ⟨q,rfl⟩ := v
      obtain ⟨z,hz,c⟩ := B.dense _ hx q
      refine ⟨z,hz,?_⟩
      intro i j y t _ k
      obtain ⟨rfl,rfl⟩ := ordered_inj t
      rw [← map_at B.left.1 k]
      exact (cut_test_iff q _ _ _).mpr c
    exact ⟨_,T.unit_mem,fun _ _ _ l w _ => (v ⟨actual_radius w,l⟩).elim⟩)
  refine ⟨a,F,fun q => ?_⟩
  have m := rc_mem P q
  exact (cut_test_iff q _ _ _).mp (h _ m _ _ _ rfl (radius_valid q) (B.left.1.2 _ (F.2 _ m).1).2)

def Represents (T : GroupCode M) (Q d E f x u : M.obj) : Prop :=
  ∃ a, M.Map a Q T.carrier ∧ (∀ r : Radius M, atR u r = M.app f (atR a r)) ∧
    ∀ q : Radius M, EventuallyR (fun r => q.small d x (M.app E (atR a r)))

def FastLift (T : GroupCode M) (Q d E f x u : M.obj) : Prop :=
  ∃ a, M.Map a Q T.carrier ∧ ∀ q : Radius M,
    atR u q = M.app f (atR a q) ∧ q.small d x (M.app E (atR a q))

theorem fast_represent (B : DensePair G T U d e E f) (P : M.Product M.omega M.omega Q)
    (D : MetricCuts G d) (hx : M.mem x G.carrier) (h : FastLift T Q d E f x u) :
    Represents T Q d E f x u := by
  obtain ⟨a,A,k⟩ := h
  exact ⟨a,A,fun r => (k r).1,fun q => ⟨q,fun r l =>
    D.upper _ _ hx (B.left.1.2 _ (A.2 _ (rc_mem P r)).1).1 _ _ l (k r).2⟩⟩

theorem represented_cauchy (B : DensePair G T U d e E f) (P : M.Product M.omega M.omega Q)
    (D : MetricCuts G d) (hx : M.mem x G.carrier) (h : Represents T Q d E f x u)
    (m : M.Map u Q U.carrier) : CauchyR U e Q u := by
  obtain ⟨a,A,k,g⟩ := h
  refine ⟨m,fun q => ?_⟩
  obtain ⟨s,b,sum,l⟩ := tiny q
  obtain ⟨i,v⟩ := g s
  refine ⟨i,fun r t lr lt => ?_⟩
  have z := (A.2 _ (rc_mem P r)).1
  have y := (A.2 _ (rc_mem P t)).1
  have zm := (B.left.1.2 _ z).1
  have ym := (B.left.1.2 _ y).1
  rw [k,k]
  apply (B.read _ _ z y q).mp
  exact D.upper _ _ zm ym _ _ l (D.triangle _ _ _ zm hx ym _ _ _ sum
    (D.symm _ _ hx zm _ (v _ lr)) (v _ lt))

theorem fast_exists (B : DensePair G T U d e E f) (N : NetMetric U C e Q L)
    (D : MetricCuts G d) (hx : M.mem x G.carrier) :
    ∃ u, M.mem u C.carrier ∧ FastLift T Q d E f x u := by
  obtain ⟨a,A,k⟩ := fast_net B N.codes hx
  obtain ⟨u,m,h⟩ := graph_compose A B.right.1
  have rep : FastLift T Q d E f x u := ⟨a,A,fun q => ⟨h _ (rc_mem N.codes q),k q⟩⟩
  exact ⟨u,(N.read _).mpr (represented_cauchy B N.codes D hx (fast_represent B N.codes D hx rep) m),rep⟩

end IU16410.DouchaMixed
