module
public import IU1183Blend
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
open Squeeze
set_option maxHeartbeats 1200000
variable {Y E : Type*} [MetricSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The initial samples alone give a lower bound for the blend. -/
theorem blend_lower {d : ℝ} (hd : 0 < d) {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc (0:ℝ) 1)
    (k : ℕ) (h1 : ∀ n, n < k → u n = 1) : min ((k:ℝ)*d) 1 ≤ blend d u := by
  let v (n : ℕ) := if n < k then u n else 0
  have hv (n) : v n ∈ Icc (0:ℝ) 1 := by
    unfold v
    split
    · exact hu n
    · exact ⟨le_rfl,zero_le_one⟩
  have hv1 (n) (h : n < k) : v n = 1 := (ite_eq_left h).trans (h1 n h)
  have hv0 (n) (h : k+2 ≤ n) : v n = 0 := ite_eq_right (by omega : ¬n < k)
  refine (blend_range hd hv k hv1 hv0).1.trans (blend_mono hd ?_)
  intro n
  unfold v
  split
  · exact le_rfl
  · exact (hu n).1

/-- Evaluate the mesh at the ceiling of each ray so it remains fixed
along the ray. All cutoffs vanish near the vertex. -/
theorem cone_blend (d : Y × MetricCone E → ℝ) (cd : Continuous d) (pd : ∀ p, 0 < d p)
    (u : ℕ → Y × MetricCone E → ℝ) (cu : ∀ n, Continuous (u n))
    (bu : ∀ n p, u n p ∈ Icc (0:ℝ) 1)
    (lo : ∀ n p, p.2.val.1 ≤ 1/2 → u n p = 0) (hi : ∀ n p, p.2.val.1 = 1 → u n p = 1)
    (mo : ∀ n (p q : Y × MetricCone E), p.1 = q.1 → ray p.2 = ray q.2 →
      p.2.val.1 ≤ q.2.val.1 → u n p ≤ u n q) :
    ∃ b : Y × MetricCone E → unitInterval, Continuous b ∧
      (∀ p, p.2.val.1 = 1 → (b p).val = 1) ∧
      (∀ p q : Y × MetricCone E, p.1 = q.1 → ray p.2 = ray q.2 →
        p.2.val.1 ≤ q.2.val.1 → (b p).val ≤ (b q).val) ∧
      (∀ p, (b p).val = blend (d (p.1,ceiling p.2)) (fun n => u n p)) := by
  let t (p : Y × MetricCone E) := p.2.val.1
  let a (p : Y × MetricCone E) := d (p.1,ceiling p.2)
  let f (p : Y × MetricCone E) := blend (a p) (fun n => u n p)
  have pa (p) : 0 < a p := pd _
  have ct : Continuous t := (continuous_subtype_val.comp continuous_snd).fst
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : 0 < t p
    · have ca : ContinuousAt a p := cd.continuousAt.comp (continuousAt_ceiling p hp)
      exact continuousAt_blend (pa p) ca (fun n => (cu n).continuousAt)
    refine (show ContinuousAt (fun _ => (0:ℝ)) p from continuousAt_const).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt ct continuous_const).mem_nhds
      (show t p < 1/2 by linarith)] with q hq
    unfold f
    rw [show (fun n => u n q) = fun _ => 0 by exact funext (fun n => lo n q (le_of_lt hq))]
    exact blend_const (pa q) 0
  refine ⟨fun p => ⟨f p,blend_bounds (pa p) (fun n => bu n p)⟩,
    cf.subtype_mk _,?_,?_,fun _ => rfl⟩
  · intro p hp
    change blend (a p) (fun n => u n p) = 1
    rw [show (fun n => u n p) = fun _ => 1 by exact funext (fun n => hi n p hp)]
    exact blend_const (pa p) 1
  · intro p q hy hr hle
    have he : ceiling p.2 = ceiling q.2 :=
      Subtype.ext (Prod.ext rfl (congrArg (fun w => (1:ℝ) • w) hr))
    have ha : a p = a q := by unfold a; rw [hy,he]
    change blend (a p) (fun n => u n p) ≤ blend (a q) (fun n => u n q)
    rw [ha]
    exact blend_mono (pa q) (fun n => mo n p q hy hr hle)

#print axioms blend_lower
#print axioms cone_blend
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
end
