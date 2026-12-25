module
public import IU1183SqueezeRay
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open Squeeze
set_option maxHeartbeats 1200000

/-- Vertical squeezing in Toruńczyk's correction B1. Each normalized
ray is fixed, the two heights at its ends are fixed, and the map
is stationary outside the prescribed open set in the base. -/
theorem squeeze_closed {Y E : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set (Y × MetricCone E)) (hA : IsClosed A) (miss : ∀ y h, (y,Cone.rim h) ∉ A)
    (ε : Y → ℝ) (hc : Continuous ε) (hp : ∀ y, 0 < ε y)
    (N O : Set Y) (hn : IsClosed N) (ho : IsOpen O) (hno : N ⊆ O)
    (ha : A ⊆ N ×ˢ univ) :
    ∃ f : (Y × MetricCone E) ≃ₜ (Y × MetricCone E),
      (∀ p, (f p).1 = p.1) ∧ (∀ p ∈ A, (f p).2.val.1 < ε p.1) ∧
      (∀ p, p.1 ∉ O → f p = p) ∧ ∀ p, (f p).2.val.1 ≤ p.2.val.1 := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  by_cases he : A.Nonempty
  case neg =>
    exact ⟨Homeomorph.refl _,fun _ => rfl,fun p h => False.elim (he ⟨p,h⟩),
      fun _ _ => rfl,fun _ => le_rfl⟩
  obtain ⟨c,cn,co,cb⟩ := exists_continuous_zero_one_of_isClosed hn ho.isClosed_compl
    (disjoint_left.mpr fun _ h h' => h' (hno h))
  let g (y : Y) := max (c y) (min 1 (ε y / 2))
  have cg : Continuous g := c.continuous.max (continuous_const.min (hc.div_const _))
  have hg (y : Y) : g y ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_max_of_lt_right (lt_min zero_lt_one (half_pos (hp y))),
      max_le (cb y).2 (min_le_left _ _)⟩
  have gn (y : Y) (hy : y ∈ N) : g y < ε y := by
    have hz : c y = 0 := cn hy
    exact max_lt (hz.trans_lt (hp y)) ((min_le_right _ _).trans_lt (half_lt_self (hp y)))
  have go (y : Y) (hy : y ∉ O) : g y = 1 := by
    have h1 : c y = 1 := co hy
    exact le_antisymm (hg y).2 (h1.symm.trans_le (le_max_left _ _))
  let D := Y × MetricCone E
  let d (p : D) := min 1 (infDist (p.1,ceiling p.2) A)
  have hd (p : D) : d p ∈ Ioc (0:ℝ) 1 := by
    refine ⟨lt_min zero_lt_one ((hA.notMem_iff_infDist_pos he).mp ?_),min_le_left _ _⟩
    obtain ⟨w,hw⟩ := ceiling_rim p.2
    rw [hw]
    exact miss _ _
  have cd (p : D) (h : 0 < p.2.val.1) : ContinuousAt d p :=
    continuousAt_const.min ((continuous_infDist_pt A).continuousAt.comp (continuousAt_ceiling p h))
  have da (p : D) (h : p ∈ A) : d p ≤ 1 - p.2.val.1 := by
    have h' : infDist (p.1,ceiling p.2) A ≤ dist (p.1,ceiling p.2) (p.1,p.2) :=
      infDist_le_dist_of_mem h
    rw [dist_prod_same_left,ceiling_dist] at h'
    exact (min_le_right _ _).trans h'
  let t (p : D) := p.2.val.1
  have ct : Continuous t := (continuous_subtype_val.comp continuous_snd).fst
  have ht (p : D) : t p ∈ Icc (0:ℝ) 1 := p.2.2.1
  let L (p : D) := lower (g p.1) (d p) (t p)
  let R (p : D) := raise (g p.1) (d p) (t p)
  have bl (p : D) : g p.1 * t p ≤ L p ∧ L p ≤ t p :=
    lower_bounds (hg _) (hd p) (ht p)
  have br (p : D) : t p ≤ R p ∧ R p ≤ 1 ∧ R p ≤ t p / g p.1 :=
    raise_bounds (hg _) (hd p) (ht p)
  have hl (p : D) : L p ∈ Icc (0:ℝ) 1 :=
    ⟨(mul_nonneg (hg _).1.le (ht p).1).trans (bl p).1,(bl p).2.trans (ht p).2⟩
  have hr (p : D) : R p ∈ Icc (0:ℝ) 1 :=
    ⟨(ht p).1.trans (br p).1,(br p).2.1⟩
  let l (p : D) := (p.1,point p.2 (L p) (hl p))
  let r (p : D) := (p.1,point p.2 (R p) (hr p))
  have cl : Continuous l := by
    refine continuous_point L hl ?_ t ct (fun p => (bl p).2) (fun _ h => h)
    intro p h
    exact (((cg.comp continuous_fst).continuousAt).mul ct.continuousAt).max
      (continuousAt_const.sub ((continuousAt_const.sub ct.continuousAt).div (cd p h) (hd p).1.ne'))
  have cr : Continuous r := by
    refine continuous_point R hr ?_ (fun p => t p / g p.1)
      (ct.div (cg.comp continuous_fst) (fun p => (hg p.1).1.ne'))
      (fun p => (br p).2.2) (fun p h => by change t p = 0 at h; rw [h,zero_div])
    intro p h
    exact (ct.continuousAt.div (cg.comp continuous_fst).continuousAt (hg p.1).1.ne').min
      (continuousAt_const.sub ((cd p h).mul (continuousAt_const.sub ct.continuousAt)))
  have rl : LeftInverse r l := by
    intro p
    have h (h' : 0 < p.2.val.1) : 0 < L p :=
      (mul_pos (hg _).1 h').trans_le (bl p).1
    refine Prod.ext rfl (point_point (hl p) (hr (l p)) h ?_)
    have e : d (l p) = d p := by
      unfold d l
      dsimp only
      rw [ceiling_point _ _ _ h]
    change raise (g p.1) (d (l p)) (L p) = t p
    rw [e]
    exact raise_lower (hg _).1 (hd p).1 _
  have lr : RightInverse r l := by
    intro p
    have h (h' : 0 < p.2.val.1) : 0 < R p := h'.trans_le (br p).1
    refine Prod.ext rfl (point_point (hr p) (hl (r p)) h ?_)
    have e : d (r p) = d p := by
      unfold d r
      dsimp only
      rw [ceiling_point _ _ _ h]
    change lower (g p.1) (d (r p)) (R p) = t p
    rw [e]
    exact lower_raise (hg _).1 (hd p).1 _
  refine ⟨⟨⟨l,r,rl,lr⟩,cl,cr⟩,fun _ => rfl,?_,?_,fun p => (bl p).2⟩
  · intro p h
    exact (lower_small (hg _) (hd p) (ht p) (da p h)).trans_lt (gn _ (ha h).1)
  · intro p h
    refine Prod.ext rfl (point_eq (hl p) ?_)
    unfold L
    rw [go p.1 h]
    exact lower_one (hd p) (ht p)

#check squeeze_closed
#print axioms squeeze_closed
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

