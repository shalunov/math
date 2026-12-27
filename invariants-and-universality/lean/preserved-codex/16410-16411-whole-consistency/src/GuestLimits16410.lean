import GuestChoice16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

variable {T U C : GroupCode M} {E f L t A a : M.obj}

theorem represented_cuts (B : DensePair G T U d e E f) (N : NetMetric U C e Q L)
    (D : MetricCuts G d) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (hu : M.mem u C.carrier) (hv : M.mem v C.carrier)
    (a : Represents T Q d E f x u) (b : Represents T Q d E f y v) (q : Radius M) :
    q.small d x y ↔ q.small L u v := by
  obtain ⟨a,A,i,k⟩ := a
  obtain ⟨b,F,j,h⟩ := b
  have am (r : Radius M) : M.mem (atR a r) T.carrier := (A.2 _ (rc_mem N.codes r)).1
  have bm (r : Radius M) : M.mem (atR b r) T.carrier := (F.2 _ (rc_mem N.codes r)).1
  have em (r : Radius M) := (B.left.1.2 _ (am r)).1
  have fm (r : Radius M) := (B.left.1.2 _ (bm r)).1
  have eq (r s : Radius M) :
      s.small e (atR u r) (atR v r) ↔ s.small d (M.app E (atR a r)) (M.app E (atR b r)) := by
    rw [i,j]
    exact (B.read _ _ (am r) (bm r) s).symm
  rw [N.dist _ _ hu hv]
  constructor
  · intro p
    obtain ⟨s,l,n,g⟩ := D.rounded _ _ hx hy _ p
    obtain ⟨t,st,ts,tq,qt⟩ := middle_price D l n
    obtain ⟨c,r⟩ := pad_price D st ts
    exact ⟨t,tq,qt,((k c).and (h c)).imp (fun z pair =>
      (eq z t).mpr (r _ _ _ _ hx hy (em z) (fm z) g pair.1 pair.2))⟩
  rintro ⟨s,l,n,p⟩
  obtain ⟨c,r⟩ := pad_price D l n
  obtain ⟨z,m,g,t⟩ := (p.and ((k c).and (h c))).hit
  exact r _ _ _ _ (em z) (fm z) hx hy ((eq z s).mp m)
    (D.symm _ _ hx (em z) _ g) (D.symm _ _ hy (fm z) _ t)

theorem represented_prod (B : DensePair G T U d e E f) (N : NetMetric U C e Q L)
    (D : MetricCuts G d) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (hu : M.mem u C.carrier) (hv : M.mem v C.carrier)
    (a : Represents T Q d E f x u) (b : Represents T Q d E f y v) :
    Represents T Q d E f (G.prod x y) (C.prod u v) := by
  obtain ⟨a,A,i,k⟩ := a
  obtain ⟨b,F,j,h⟩ := b
  obtain ⟨c,J,m⟩ := pointwise_prod T A F
  have am (r : Radius M) : M.mem (atR a r) T.carrier := (A.2 _ (rc_mem N.codes r)).1
  have bm (r : Radius M) : M.mem (atR b r) T.carrier := (F.2 _ (rc_mem N.codes r)).1
  have cm (r : Radius M) : atR c r = T.prod (atR a r) (atR b r) := m _ (rc_mem N.codes r)
  refine ⟨c,J,?_,?_⟩
  · intro r
    have eq : atR (C.prod u v) r = U.prod (atR u r) (atR v r) := N.mul _ _ hu hv _ (rc_mem N.codes r)
    rw [eq,cm,B.right.2.2 _ _ (am r) (bm r),i,j]
  intro q
  obtain ⟨s,w,sum,l⟩ := tiny q
  apply ((k s).and (h s)).imp
  intro r p
  rw [cm,B.left.2.2 _ _ (am r) (bm r)]
  exact mul_control D hx hy (B.left.1.2 _ (am r)).1 (B.left.1.2 _ (bm r)).1 sum l p.1 p.2

theorem represented_id (B : DensePair G T U d e E f) (N : NetMetric U C e Q L)
    (D : MetricCuts G d) :
    Represents T Q d E f G.id C.id := by
  obtain ⟨_,_,J,_⟩ := pull_cuts D B.left
  obtain ⟨a,h,i⟩ := net_const J N.codes T.unit_mem
  have eq (r : Radius M) : atR a r = T.id := i _ (rc_mem N.codes r)
  refine ⟨a,h.1,?_,?_⟩
  · intro r
    rw [eq,B.right.2.1]
    exact N.unit _ (rc_mem N.codes r)
  intro q
  refine ⟨q,fun r _ => ?_⟩
  dsimp only
  rw [eq,B.left.2.1]
  exact D.diag _ G.unit_mem q

end IU16410.DouchaMixed
