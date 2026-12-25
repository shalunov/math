module
public import IU1183SqueezeRay
import Mathlib.Topology.MetricSpace.HausdorffDistance
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
open Squeeze
set_option maxHeartbeats 1200000
variable {Y E : Type*} [MetricSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One monotone cutoff along each ray. The clearance at the upper
endpoint controls the depth in which the cutoff can be positive. -/
private theorem strip (A : Set (Y × MetricCone E)) (ha : IsOpen A)
    (ht : ∀ p : Y × MetricCone E, p.2.val.1 = 1 → p ∈ A) :
    ∃ u : Y × MetricCone E → ℝ, Continuous u ∧
      (∀ p, u p ∈ Icc (0:ℝ) 1) ∧
      (∀ p, p.2.val.1 ≤ 1/2 → u p = 0) ∧
      (∀ p, p ∉ A → u p = 0) ∧
      (∀ p : Y × MetricCone E, p.2.val.1 = 1 → p ∈ interior {z | u z = 1}) ∧
      ∀ p q : Y × MetricCone E, p.1 = q.1 → ray p.2 = ray q.2 →
        p.2.val.1 ≤ q.2.val.1 → u p ≤ u q := by
  let t (p : Y × MetricCone E) := p.2.val.1
  have ct : Continuous t := (continuous_subtype_val.comp continuous_snd).fst
  let B := (A ∩ {p | 1/2 < t p})ᶜ
  have cb : IsClosed B := (ha.inter (isOpen_lt continuous_const ct)).isClosed_compl
  let d (p : Y × MetricCone E) := infDist (p.1,ceiling p.2) B
  have pd (p) : 0 < d p := by
    have ne : B.Nonempty := by
      refine ⟨(p.1,point p.2 0 ⟨le_rfl,zero_le_one⟩),fun h => ?_⟩
      exact (show (1:ℝ)/2 < 0 from h.2).not_ge (by norm_num)
    exact (cb.notMem_iff_infDist_pos ne).mp (fun h => h
      ⟨ht _ rfl,show (1:ℝ)/2 < 1 from by norm_num⟩)
  have cd (p) (hp : 0 < t p) : ContinuousAt d p :=
    (continuous_infDist_pt B).continuousAt.comp (continuousAt_ceiling p hp)
  let v (p : Y × MetricCone E) := 2 - 2 * (1 - t p) / d p
  have cv (p) (hp : 0 < t p) : ContinuousAt v p :=
    continuousAt_const.sub ((continuousAt_const.mul (continuousAt_const.sub
      ct.continuousAt)).div (cd p hp) (pd p).ne')
  let u (p : Y × MetricCone E) := min 1 (max 0 (v p))
  have zero (p : Y × MetricCone E) (hp : p ∈ B) : u p = 0 := by
    have h : d p ≤ dist (p.1,ceiling p.2) (p.1,p.2) := infDist_le_dist_of_mem hp
    rw [dist_prod_same_left,ceiling_dist] at h
    have hv : v p ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ (pd p)).mpr
      (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)))
    rw [show u p = min 1 (max 0 (v p)) from rfl,max_eq_left hv,min_eq_right zero_le_one]
  have low (p) (hp : t p ≤ 1/2) : u p = 0 := zero p (fun h => hp.not_gt h.2)
  refine ⟨u,?_,fun _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩,
    low,fun p h => zero p (fun h' => h h'.1),?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : 0 < t p
    · exact continuousAt_const.min (continuousAt_const.max (cv p hp))
    refine (show ContinuousAt (fun _ => (0:ℝ)) p from continuousAt_const).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt ct continuous_const).mem_nhds
      (show t p < 1/2 by linarith)] with q hq
    exact low q (le_of_lt hq)
  · intro p hp
    change t p = 1 at hp
    have h : 1 < v p := by unfold v; rw [hp]; norm_num
    apply mem_interior_iff_mem_nhds.mpr
    have hn := (cv p (show 0 < t p by rw [hp]; exact zero_lt_one)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds h)
    refine mem_of_superset hn (fun q hq => ?_)
    exact min_eq_left ((le_of_lt hq).trans (le_max_right _ _))
  · intro p q hf hr hl
    have he : ceiling p.2 = ceiling q.2 :=
      Subtype.ext (Prod.ext rfl (congrArg (fun w => (1:ℝ) • w) hr))
    have ed : d p = d q := by unfold d; rw [hf,he]
    refine min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_left ?_ _))
    rw [ed]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) (by norm_num)) (pd q).le

/-- Refine any open neighborhood of K by strips along the rays.
The closure nesting and the flat regions on both sides of each strip
give control on neighborhoods of entire fibres of r. -/
theorem nested (r : Y × MetricCone E → Y) (cr : Continuous r) (K : Set Y)
    (hk : IsClosed K) (top : ∀ p, p.2.val.1 = 1 → r p ∈ K)
    (basis : ∀ V : Set (Y × MetricCone E), IsOpen V →
      (∀ p : Y × MetricCone E, p.2.val.1 = 1 → p ∈ V) →
      ∃ U : Set Y, IsOpen U ∧ K ⊆ U ∧ r ⁻¹' U ⊆ V)
    (O : Set Y) (ho : IsOpen O) (ko : K ⊆ O) :
    ∃ (P : ℕ → Set Y) (u : ℕ → Y × MetricCone E → ℝ), P 0 = O ∧
      (∀ n, IsOpen (P n)) ∧ (∀ n, K ⊆ P n) ∧ (∀ n, closure (P (n+1)) ⊆ P n) ∧
      (∀ n, Continuous (u n)) ∧ (∀ n p, u n p ∈ Icc (0:ℝ) 1) ∧
      (∀ n p, p.2.val.1 ≤ 1/2 → u n p = 0) ∧
      (∀ n p, r p ∉ P n → u n p = 0) ∧
      (∀ n p, r p ∈ P (n+1) → u n p = 1) ∧
      ∀ n (p q : Y × MetricCone E), p.1=q.1 → ray p.2=ray q.2 →
        p.2.val.1 ≤ q.2.val.1 → u n p ≤ u n q := by
  let W := {U : Set Y // IsOpen U ∧ K ⊆ U}
  choose v c a b e f g using fun U : W =>
    strip (r ⁻¹' U.val) (U.2.1.preimage cr) (fun p hp => U.2.2 (top p hp))
  have step (U : W) : ∃ T : W, closure T.val ⊆ U.val ∧
      ∀ p, r p ∈ T.val → v U p = 1 := by
    obtain ⟨L,hL,hkL,hsub⟩ := basis _ isOpen_interior (f U)
    obtain ⟨T,hT,hkT,ht⟩ := normal_exists_closure_subset hk (U.2.1.inter hL)
      (subset_inter U.2.2 hkL)
    exact ⟨⟨T,hT,hkT⟩,fun _ h => (ht h).1,fun _ h =>
      (show _ ∈ {z | v U z = 1} from interior_subset (hsub (ht (subset_closure h)).2))⟩
  choose next sub one using step
  let s : ℕ → W := Nat.rec ⟨O,ho,ko⟩ (fun _ => next)
  exact ⟨fun n => (s n).val,fun n => v (s n),rfl,fun n => (s n).2.1,
    fun n => (s n).2.2,fun n => sub (s n),fun n => c (s n),fun n => a (s n),
    fun n => b (s n),fun n => e (s n),fun n => one (s n),fun n => g (s n)⟩

#check nested
#print axioms nested
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
end
