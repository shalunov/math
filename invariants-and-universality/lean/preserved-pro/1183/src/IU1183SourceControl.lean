module
public import IU1183Unknot
import all IU1183Localized
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

namespace Collapse

/-- A height bound on the output fibre and a horizontal tolerance on
the input give a single source-control neighborhood for each base point. -/
theorem source_control {Y : Type u} [MetricSpace Y] {E : Type v} [NormedAddCommGroup E]
    (R : Set ((Y × MetricCone E) × (Y × MetricCone E))) (hR : ∀ p, R ∈ 𝓝 (p,p)) :
    ∃ (ε : Y → ℝ) (D : Set (Y × Y)), Continuous ε ∧ (∀ y, 0 < ε y) ∧
      (∀ y, ε y ≤ 1/3) ∧ (∀ y, D ∈ 𝓝 (y,y)) ∧
      ∀ k : Y, ∃ U ∈ 𝓝 k, ∀ x y : Y × MetricCone E, ∀ s ∈ U, ∀ t ∈ U,
        (s,x.1) ∈ D → (t,y.1) ∈ D → x.2.val.1 < ε x.1 → y.2.val.1 < ε y.1 → (x,y) ∈ R := by
  let v : MetricCone E := ⟨(0,0),⟨le_rfl,zero_le_one⟩,Or.inr rfl⟩
  obtain ⟨r,cr,pr,h⟩ := move_radius R hR
  let d (s : Y) := r (s,v)
  have cd : Continuous d := cr.comp (continuous_id.prodMk continuous_const)
  have pd (s : Y) : 0 < d s := pr _
  let ε (s : Y) := min (1/3) (d s / 2)
  let D := {p : Y × Y | dist p.1 p.2 < d p.1 ∧ d p.2 < 2 * d p.1}
  have op : IsOpen D :=
    (isOpen_lt (continuous_fst.dist continuous_snd) (cd.comp continuous_fst)).inter
      (isOpen_lt (cd.comp continuous_snd) (continuous_const.mul (cd.comp continuous_fst)))
  refine ⟨ε,D,continuous_const.min (cd.div_const _),
    fun y => lt_min (by norm_num) (half_pos (pd y)), fun y => min_le_left _ _,
    fun y => op.mem_nhds ⟨by rw [dist_self]; exact pd y,by linarith [pd y]⟩,fun k => ?_⟩
  let U := ball k (d k) ∩ {s | d s < 2 * d k}
  have hu : U ∈ 𝓝 k := inter_mem (ball_mem_nhds k (pd k))
    ((isOpen_lt cd continuous_const).mem_nhds (show d k < 2*d k by linarith [pd k]))
  have near (x : Y × MetricCone E) (s : Y) (hs : s ∈ U) (hx : (s,x.1) ∈ D)
      (hh : x.2.val.1 < ε x.1) : dist (k,v) x < 3 * r (k,v) := by
    have a : dist s k < d k := hs.1
    have b : d s < 2 * d k := hs.2
    have c : dist s x.1 < d s := hx.1
    have e : d x.1 < 2 * d s := hx.2
    change max (dist k x.1) (dist v x.2) < 3 * d k
    apply max_lt
    · linarith [dist_triangle_left k x.1 s,dist_comm k s,dist_comm s x.1]
    · rw [dist_comm]
      change dist x.2.val (0,0) < 3*d k
      rw [Cone.vertex_dist]
      linarith [hh.trans_le (min_le_right (1/3) (d x.1 / 2)),pd k]
  exact ⟨U,hu,fun x y s hs t ht hx hy a b => h _ _ _ (near x s hs hx a) (near y t ht hy b)⟩

#print axioms source_control
end Collapse
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

