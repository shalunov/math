import CauchyGroup16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

variable {C : GroupCode M} {L : M.obj}

theorem lim_congr {a b x y : M.obj} {q : Radius M}
    (h : ∀ r t : Radius M, t.small d (atR a r) (atR b r) ↔ t.small d (atR x r) (atR y r)) :
    LimSmall d a b q ↔ LimSmall d x y q := by
  constructor
  · exact fun ⟨t,l,n,p⟩ => ⟨t,l,n,p.imp (fun r => (h r t).mp)⟩
  exact fun ⟨t,l,n,p⟩ => ⟨t,l,n,p.imp (fun r => (h r t).mpr)⟩

theorem net_metric (D : MetricCuts G d) (C' : NetGroup G C d Q)
    (R : ∀ u v, M.mem u C.carrier → M.mem v C.carrier → ∀ q : Radius M,
      q.small L u v ↔ LimSmall d u v q) : MetricCuts C L := by
  have P := C'.codes
  have val {a} (ha : M.mem a C.carrier) := ((C'.read _).mp ha).val P
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u v hu hv
    obtain ⟨a,_⟩ := D.finite _ _ G.unit_mem G.unit_mem
    obtain ⟨i,I⟩ := ((C'.read _).mp hu).2 a
    obtain ⟨j,J⟩ := ((C'.read _).mp hv).2 a
    obtain ⟨t,ti,tj⟩ := rmin i j
    obtain ⟨b,k⟩ := D.finite _ _ (val hu t) (val hv t)
    obtain ⟨c,ac⟩ := radius_sum_exists a b
    obtain ⟨s,cs⟩ := radius_sum_exists c a
    obtain ⟨q,sq⟩ := radius_sum_exists s a
    have l := radius_sum_strict_left sq
    refine ⟨q,(R _ _ hu hv _).mpr ⟨s,l.1,l.2,t,fun r lr => ?_⟩⟩
    exact D.triangle _ _ _ (val hu r) (val hv t) (val hv r) _ _ _ cs
      (D.triangle _ _ _ (val hu r) (val hu t) (val hv t) _ _ _ ac
        (I r t (exact_radius_compare_trans lr ti) ti) k) (J t r tj (exact_radius_compare_trans lr tj))
  · intro u v hu hv q r le hit
    obtain ⟨a,s,t,k⟩ := (R _ _ hu hv _).mp hit
    exact (R _ _ hu hv _).mpr ⟨a,exact_radius_compare_trans s le,
      fun h => t (exact_radius_compare_trans le h),k⟩
  · intro u v hu hv q hit
    obtain ⟨a,s,t,k⟩ := (R _ _ hu hv _).mp hit
    obtain ⟨b,h,i,j,l⟩ := middle_price D s t
    exact ⟨b,j,l,(R _ _ hu hv _).mpr ⟨a,h,i,k⟩⟩
  · intro u hu q
    obtain ⟨a,l,n,_⟩ := D.rounded _ _ G.unit_mem G.unit_mem q (D.diag _ G.unit_mem q)
    exact (R _ _ hu hu _).mpr ⟨a,l,n,a,fun r _ => D.diag _ (val hu r) _⟩
  · intro u v hu hv q hit
    obtain ⟨a,s,t,k⟩ := (R _ _ hu hv _).mp hit
    exact (R _ _ hv hu _).mpr ⟨a,s,t,k.imp (fun r => D.symm _ _ (val hu r) (val hv r) _)⟩
  · intro u v w hu hv hw q r s sum h g
    obtain ⟨a,l,n,k⟩ := (R _ _ hu hv _).mp h
    obtain ⟨b,m,_,p⟩ := (R _ _ hv hw _).mp g
    obtain ⟨c,ab⟩ := radius_sum_exists a b
    obtain ⟨j,ar⟩ := radius_sum_exists a r
    have cj := price_mono_right m ab ar
    have js := price_strict_left l n ar sum
    exact (R _ _ hu hw _).mpr ⟨c,exact_radius_compare_trans cj js.1,
      fun z => js.2 (exact_radius_compare_trans z cj),(k.and p).imp
        (fun t pair => D.triangle _ _ _ (val hu t) (val hv t) (val hw t) _ _ _ ab pair.1 pair.2)⟩
  · intro u v w hu hv hw q
    rw [R _ _ hv hw,R _ _ (product_mem C hu hv) (product_mem C hu hw)]
    apply lim_congr
    intro r t
    unfold atR
    rw [C'.mul _ _ hu hv _ (rc_mem P r),C'.mul _ _ hu hw _ (rc_mem P r)]
    exact D.left _ _ _ (val hu r) (val hv r) (val hw r) t
  intro u v w hu hv hw q
  rw [R _ _ hv hw,R _ _ (product_mem C hv hu) (product_mem C hw hu)]
  apply lim_congr
  intro r t
  unfold atR
  rw [C'.mul _ _ hv hu _ (rc_mem P r),C'.mul _ _ hw hu _ (rc_mem P r)]
  exact D.right _ _ _ (val hu r) (val hv r) (val hw r) t

structure NetMetric (G C : GroupCode M) (d Q L : M.obj) : Prop extends NetGroup G C d Q where
  dist : ∀ u v, M.mem u C.carrier → M.mem v C.carrier → ∀ q : Radius M,
      q.small L u v ↔ LimSmall d u v q
  cuts : MetricCuts C L

theorem net_space (D : MetricCuts G d) :
    ∃ C : GroupCode M, ∃ Q L, NetMetric G C d Q L := by
  obtain ⟨Q,P⟩ := M.cartesian M.omega M.omega
  obtain ⟨C,c⟩ := net_group D P
  obtain ⟨L,r⟩ := lim_graph d C.carrier P c.read
  exact ⟨C,Q,L,c,r,net_metric D c r⟩

theorem net_centers (D : MetricCuts G d) (N : NetMetric G C d Q L) :
    ∃ f, M.Map f G.carrier C.carrier ∧
    (∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
      q.small L (M.app f x) (M.app f y) ↔ q.small d x y) ∧
    ∀ u, M.mem u C.carrier → ∀ q : Radius M, ∃ x, M.mem x G.carrier ∧ q.small L u (M.app f x) := by
  obtain ⟨p,h⟩ := M.relate G.carrier C.carrier (M.env Q)
    (fun s => ∀ i, M.mem i (s 2) → M.atPair (s 1) i (s 0)) (by sets16410)
  change M.Rel G.carrier C.carrier p (fun x u => ∀ i, M.mem i Q → M.atPair u i x) at h
  obtain ⟨f,F,k⟩ := select h (fun x hx => by
    obtain ⟨u,U,a⟩ := net_const D N.codes hx
    exact ⟨_,(N.read _).mpr U,fun i hi => (a i hi) ▸ (U.1.2 _ hi).2⟩)
  have ev {x} (hx : M.mem x G.carrier) (r : Radius M) : atR (M.app f x) r = x :=
    map_at ((N.read _).mp (F.2 _ hx).1).1 (k _ hx _ (rc_mem N.codes r))
  refine ⟨f,F,?_,?_⟩
  · intro x y hx hy q
    rw [N.dist _ _ (F.2 _ hx).1 (F.2 _ hy).1]
    constructor
    · rintro ⟨a,l,_,p⟩
      obtain ⟨r,z⟩ := p.hit
      rw [ev hx,ev hy] at z
      exact D.upper _ _ hx hy _ _ l z
    intro h
    obtain ⟨a,l,n,p⟩ := D.rounded _ _ hx hy q h
    refine ⟨a,l,n,a,fun r _ => ?_⟩
    dsimp only
    rw [ev hx,ev hy]
    exact p
  intro u hu q
  have U := (N.read _).mp hu
  obtain ⟨a,l,n,_⟩ := D.rounded _ _ G.unit_mem G.unit_mem q (D.diag _ G.unit_mem q)
  obtain ⟨t,h⟩ := U.2 a
  have x := U.val N.codes t
  refine ⟨_,x,(N.dist _ _ hu (F.2 _ x).1 _).mpr ⟨a,l,n,t,fun r lr => ?_⟩⟩
  dsimp only
  rw [ev x]
  exact h r t lr (price_refl _)

end IU16410.DouchaMixed
