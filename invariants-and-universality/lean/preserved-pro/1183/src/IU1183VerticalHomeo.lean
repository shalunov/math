module
public import IU1183SqueezeRay
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
open Squeeze
set_option maxHeartbeats 1600000

/-- Continuous change of height on every ray. Inverting along a
nonzero ray uses strict increase and the intermediate value theorem.
The linear lower bound gives control of the inverse at the vertex. -/
theorem reparam {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Y × MetricCone E → ℝ) (ct : Continuous t) (bd : ∀ p, t p ∈ Icc (0:ℝ) 1)
    (hz : ∀ p, p.2.val.1 = 0 → t p = 0) (ho : ∀ p, p.2.val.1 = 1 → t p = 1)
    (inc : ∀ (p q : Y × MetricCone E), p.1 = q.1 → ray p.2 = ray q.2 →
      p.2.val.1 < q.2.val.1 → t p < t q)
    (a : Y → ℝ) (ca : Continuous a) (pa : ∀ y, 0 < a y)
    (lo : ∀ p, a p.1 * p.2.val.1 ≤ t p) :
    ∃ L : (Y × MetricCone E) ≃ₜ (Y × MetricCone E),
      ∀ p, L p = (p.1,point p.2 (t p) (bd p)) := by
  let D := Y × MetricCone E
  let u (p : D) := p.2.val.1
  have cu : Continuous u := (continuous_subtype_val.comp continuous_snd).fst
  have pos (p : D) (h : 0 < u p) : 0 < t p := (mul_pos (pa _) h).trans_le (lo p)
  let P (p : D) (s : unitInterval) : D := (p.1,point p.2 s.val s.property)
  let h (p : D) (s : unitInterval) : ℝ := t (P p s)
  have ch (p : D) : Continuous (h p) := by
    refine ct.comp (show Continuous (P p) from continuous_const.prodMk ?_)
    exact (continuous_subtype_val.prodMk (continuous_subtype_val.smul continuous_const)).subtype_mk _
  have sm (p : D) : StrictMono (h p) := by
    intro s v hsv
    have hv : 0 < v.val := lt_of_le_of_lt s.property.1 hsv
    rcases s.property.1.eq_or_lt with hs | hs
    · exact (hz (P p s) hs.symm).trans_lt (pos (P p v) hv)
    exact inc (P p s) (P p v) rfl
      ((ray_point p.2 s.val s.property (fun _ => hs)).trans
        (ray_point p.2 v.val v.property (fun _ => hv)).symm) hsv
  have sur (p : D) : ∃ s : unitInterval, h p s = u p := by
    refine intermediate_value_univ 0 1 (ch p) ?_
    rw [show h p 0 = 0 from hz _ rfl, show h p 1 = 1 from ho _ rfl]
    exact p.2.2.1
  choose r hr using sur
  have cr (p : D) (hp : 0 < u p) : ContinuousAt r p := by
    have c (s : unitInterval) : ContinuousAt (fun q => h q s) p := by
      refine ct.continuousAt.comp (show ContinuousAt (fun q => P q s) p from
        continuousAt_fst.prodMk ?_)
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      exact continuousAt_const.prodMk (continuousAt_const.smul (continuousAt_ray p hp))
    refine tendsto_order.2 ⟨fun s hs => ?_,fun s hs => ?_⟩
    · filter_upwards [(c s).eventually_lt cu.continuousAt ((sm p hs).trans_eq (hr p))] with q hq
      exact (sm q).lt_iff_lt.mp (hq.trans_eq (hr q).symm)
    · filter_upwards [cu.continuousAt.eventually_lt (c s) ((hr p).symm.trans_lt (sm p hs))] with q hq
      exact (sm q).lt_iff_lt.mp ((hr q).trans_lt hq)
  let f (p : D) : D := (p.1,point p.2 (t p) (bd p))
  let g (p : D) : D := P p (r p)
  have cf : Continuous f :=
    continuous_point t bd (fun _ _ => ct.continuousAt) t ct (fun _ => le_rfl) hz
  have cg : Continuous g := by
    refine continuous_point (fun p => (r p).val) (fun p => (r p).property)
      (fun p hp => continuous_subtype_val.continuousAt.comp (cr p hp))
      (fun p => u p / a p.1) (cu.div (ca.comp continuous_fst) (fun p => (pa p.1).ne')) ?_ ?_
    · intro p
      rw [le_div_iff₀ (pa _),mul_comm]
      exact (lo (g p)).trans_eq (hr p)
    · intro p hp
      change u p = 0 at hp
      rw [hp,zero_div]
  have gf : LeftInverse g f := by
    intro p
    let s : unitInterval := ⟨u p,p.2.2.1⟩
    have hs : P (f p) s = p :=
      Prod.ext rfl (point_point (bd p) s.property (pos p) rfl)
    have he : r (f p) = s := (sm (f p)).injective
      ((hr (f p)).trans (congrArg t hs.symm))
    exact (congrArg (P (f p)) he).trans hs
  have fg : RightInverse g f := by
    intro p
    have hp (hu : 0 < u p) : 0 < (r p).val := by
      refine (r p).property.1.lt_of_ne (fun e => hu.ne ?_)
      exact (hz (g p) e.symm).symm.trans (hr p)
    exact Prod.ext rfl (point_point (r p).property (bd (g p)) hp (hr p))
  exact ⟨⟨⟨f,g,gf,fg⟩,cf,cg⟩,fun _ => rfl⟩

#check reparam
#print axioms reparam
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
end
