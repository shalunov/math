import GuestLimits16410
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

theorem extend_dense_pair (B : DensePair G T U d e E f) (N : NetMetric U C e Q L)
    (D : MetricCuts G d) {p : M.obj} (S : ZeroProjection C H L p) :
    ∃ h, Hom G H h ∧ ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
      ∀ q : Radius M, q.small d x y ↔ q.small L (M.app h x) (M.app h y) := by
  obtain ⟨g,F,k⟩ := choose_nets B N D
  obtain ⟨h,J,r⟩ := graph_compose F S.hom.1
  have near {x v} (hx : M.mem x G.carrier) (hv : M.mem v C.carrier)
      (b : Represents T Q d E f x v) : M.app h x = M.app p v := by
    rw [r _ hx]
    apply S.reps.same _ _ (F.2 _ hx).1 hv
    exact fun q => (represented_cuts B N D hx hx (F.2 _ hx).1 hv (k _ hx) b q).mp (D.diag _ hx q)
  refine ⟨h,⟨J,(near G.unit_mem C.unit_mem (represented_id B N D)).trans S.hom.2.1,?_⟩,?_⟩
  · intro x y hx hy
    have a := (F.2 _ hx).1
    have b := (F.2 _ hy).1
    rw [r _ hx,r _ hy,← S.hom.2.2 _ _ a b]
    exact near (product_mem G hx hy) (product_mem C a b)
      (represented_prod B N D hx hy a b (k _ hx) (k _ hy))
  intro x y hx hy q
  have a := (F.2 _ hx).1
  have b := (F.2 _ hy).1
  rw [r _ hx,r _ hy,S.reflect N.cuts a b]
  exact represented_cuts B N D hx hy a b (k _ hx) (k _ hy) q

theorem isometric_host (gch : M.GCH) (k : M.obj) (hk : M.InfiniteCard k) (unc : M.mem M.omega k) :
    ∃ H : GroupCode M, ∃ t e, BiMetric H t e ∧ WeightEq H t k ∧
      ∀ G : GroupCode M, ∀ s d, BiMetric G s d → WeightLE G s k →
        ∃ f, Hom G H f ∧ ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
          ∀ q : Radius M, q.small d x y ↔ q.small e (M.app f x) (M.app f y) := by
  obtain ⟨T,_,U,d,size,_,D,spread,all⟩ := universal_dense_signed gch hk unc
  obtain ⟨C,Q,L,N⟩ := net_space D
  obtain ⟨H,p,S⟩ := separate_group N.cuts
  obtain ⟨t,B,w⟩ := completion_weight D N S hk size spread
  refine ⟨H,t,L,B,w,?_⟩
  intro G s e m wt
  obtain ⟨A,E,f,hull,_,j,_,onto,emb,r⟩ := all G s e m wt
  have pair := dense_pair m hull j onto emb.1 (fun _ _ a b => (r _ _ a b).1)
  exact extend_dense_pair pair N (metric_cuts_of_raw (raw_of_bimetric m).1) S

theorem metric_inputs (V : ZFCModel.{0}) (gch : V.GCH) : MetricInputs V :=
  ⟨original_sin_metrization,isometric_host gch⟩

end IU16410.DouchaMixed
