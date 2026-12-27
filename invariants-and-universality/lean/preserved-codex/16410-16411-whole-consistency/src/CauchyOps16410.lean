import CauchyCodes16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

theorem pointwise_prod (G : GroupCode M) (U : M.Map u Q G.carrier) (V : M.Map v Q G.carrier) :
    ∃ w, M.Map w Q G.carrier ∧ ∀ i, M.mem i Q →
      M.app w i = G.prod (M.app u i) (M.app v i) := by
  obtain ⟨r,p⟩ := M.relate Q G.carrier (push G.mul (push u (M.env v)))
    (fun s => ∃ x y, M.atPair (s 3) (s 0) x ∧ M.atPair (s 4) (s 0) y ∧ MulValues M (s 2) x y (s 1))
    (by unfold MulValues; sets16410)
  change M.Rel Q G.carrier r (fun i z => ∃ x y, M.atPair u i x ∧ M.atPair v i y ∧
    MulValues M G.mul x y z) at p
  obtain ⟨w,W,h⟩ := select p (fun i hi => by
    have a := U.2 _ hi
    have b := V.2 _ hi
    exact ⟨_,product_mem G a.1 b.1,_,_,a.2,b.2,(mul_values_iff G a.1 b.1).mpr rfl⟩)
  refine ⟨w,W,fun i hi => ?_⟩
  obtain ⟨_,_,a,b,h⟩ := h i hi
  rw [← map_at U a,← map_at V b] at h
  exact ((mul_values_iff G (U.2 _ hi).1 (V.2 _ hi).1).mp h).symm

theorem net_prod (D : MetricCuts G d) (P : M.Product M.omega M.omega Q)
    (U : CauchyR G d Q u) (V : CauchyR G d Q v) :
    ∃ w, CauchyR G d Q w ∧ ∀ i, M.mem i Q →
      M.app w i = G.prod (M.app u i) (M.app v i) := by
  obtain ⟨w,W,h⟩ := pointwise_prod G U.1 V.1
  refine ⟨w,⟨W,?_⟩,h⟩
  intro q
  obtain ⟨a,b,sum,l⟩ := tiny q
  obtain ⟨i,I⟩ := U.2 a
  obtain ⟨j,J⟩ := V.2 a
  obtain ⟨t,ti,tj⟩ := rmin i j
  refine ⟨t,fun r s lr ls => ?_⟩
  unfold atR
  rw [h _ (rc_mem P r),h _ (rc_mem P s)]
  exact mul_control D (U.val P r) (V.val P r) (U.val P s) (V.val P s) sum l
    (I _ _ (exact_radius_compare_trans lr ti) (exact_radius_compare_trans ls ti))
    (J _ _ (exact_radius_compare_trans lr tj) (exact_radius_compare_trans ls tj))

theorem net_inv (D : MetricCuts G d) (P : M.Product M.omega M.omega Q) (U : CauchyR G d Q u) :
    ∃ w, CauchyR G d Q w ∧ ∀ i, M.mem i Q → M.app w i = G.inverse (M.app u i) := by
  obtain ⟨w,W,h⟩ := graph_compose U.1 G.unary
  refine ⟨w,⟨W,?_⟩,h⟩
  intro q
  obtain ⟨a,h'⟩ := U.2 q
  refine ⟨a,fun r s lr ls => ?_⟩
  unfold atR
  rw [h _ (rc_mem P r),h _ (rc_mem P s)]
  exact inv_control D (U.val P r) (U.val P s) (h' _ _ lr ls)

theorem net_const (D : MetricCuts G d) (P : M.Product M.omega M.omega Q) (hx : M.mem x G.carrier) :
    ∃ w, CauchyR G d Q w ∧ ∀ i, M.mem i Q → M.app w i = x := by
  obtain ⟨r,p⟩ := M.relate Q G.carrier (M.env x) (fun s => s 1 = s 2) (by sets16410)
  change M.Rel Q G.carrier r (fun _ y => y = x) at p
  obtain ⟨w,W,h⟩ := select p (fun _ _ => ⟨x,hx,rfl⟩)
  refine ⟨w,⟨W,?_⟩,h⟩
  intro q
  refine ⟨q,fun r s _ _ => ?_⟩
  unfold atR
  rw [h _ (rc_mem P r),h _ (rc_mem P s)]
  exact D.diag _ hx q

end IU16410.DouchaMixed
