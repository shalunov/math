module

public import Minkowski50.Orbit
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

open MeasureTheory Finset Matrix Set Filter Topology
open scoped ENNReal
noncomputable section
local instance m50TorusMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50TorusHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50TorusProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Inhomogeneous
variable {n : ℕ}
abbrev Tor (n : ℕ) := UnitAddTorus (Fin n)
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
def μ (n : ℕ) : Measure (Tor n) := volume
instance instHaar (n : ℕ) : Measure.IsAddHaarMeasure (μ n) := by unfold μ; infer_instance
instance instProb (n : ℕ) : IsProbabilityMeasure (μ n) := by unfold μ; infer_instance

def circle (x : Vec n) : Tor n := fun i => (x i : UnitAddCircle)
lemma quotient_circle : IsOpenQuotientMap (@circle n) := by
  have h : ∀ _ : Fin n, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact IsOpenQuotientMap.piMap (f := fun _ : Fin n => fun x : ℝ => (x : UnitAddCircle)) h

lemma circle_sub (x y : Vec n) : circle (x-y) = circle x - circle y := by
  ext i
  exact AddCircle.coe_sub 1 (x i) (y i)

lemma circle_add (x y : Vec n) : circle (x+y) = circle x + circle y := by
  ext i
  exact AddCircle.coe_add 1 (x i) (y i)

lemma circle_ker {x y : Vec n} (h : circle x = circle y) : ZVec (x-y) := by
  have h0 : circle (x-y) = 0 := by rw [circle_sub,h,sub_self]
  intro i
  have he : ((x-y) i : UnitAddCircle) = 0 := congrFun h0 i
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff 1).mp he
  exact ⟨z, by simpa [zsmul_eq_mul] using hz.symm⟩

lemma ZVec.sub {x y : Vec n} (hx : ZVec x) (hy : ZVec y) : ZVec (x-y) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  exact ⟨a-b,by simp [ha,hb]⟩

lemma zzero : ZVec (0 : Vec n) := fun _ => ⟨0,by simp⟩

def squared (x : Vec n) : ℝ := ∑ i, x i ^ 2
def eImage (A : Mat n) (x : Vec n) : Euc n := WithLp.toLp 2 (A *ᵥ x)
def lat (A : Mat n) : Set (Euc n) := eImage A '' {x | ZVec x}
def q (A : Mat n) (x : Vec n) : ℝ := Metric.infDist (eImage A x) (lat A) ^ 2

lemma sq_nonnegative (x : Vec n) : 0 ≤ squared x := sum_nonneg (fun _ _ => sq_nonneg _)

lemma q_nonneg (A : Mat n) (x : Vec n) : 0 ≤ q A x := sq_nonneg _

lemma sq_dist_iff (A : Mat n) (x z : Vec n) :
    dist (eImage A x) (eImage A z) ^ 2 = squared (A *ᵥ (x-z)) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, mulVec_sub]
  rfl

lemma q_le (A : Mat n) (x : Vec n) {z : Vec n} (hz : ZVec z) :
    q A x ≤ squared (A *ᵥ (x-z)) := by
  rw [← sq_dist_iff]
  exact (sq_le_sq₀ Metric.infDist_nonneg dist_nonneg).mpr
    (Metric.infDist_le_dist_of_mem (show eImage A z ∈ lat A from ⟨z,hz,rfl⟩))

lemma le_q (A : Mat n) (x : Vec n) {r : ℝ}
    (h : ∀ z, ZVec z → r ≤ squared (A *ᵥ (x-z))) : r ≤ q A x := by
  by_cases hr : r ≤ 0
  · exact hr.trans (q_nonneg A x)
  have hh : Real.sqrt r ≤ Metric.infDist (eImage A x) (lat A) := by
    refine (Metric.le_infDist (show (lat A).Nonempty from ⟨eImage A 0,0,zzero,rfl⟩)).mpr ?_
    rintro _ ⟨z,hz,rfl⟩
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg, Real.sq_sqrt (le_of_not_ge hr), sq_dist_iff]
    exact h z hz
  exact (Real.sq_sqrt (le_of_not_ge hr)).symm.trans_le
    ((sq_le_sq₀ (Real.sqrt_nonneg r) Metric.infDist_nonneg).mpr hh)

lemma q_fiber_le (A : Mat n) {x y : Vec n} (h : circle x = circle y) : q A x ≤ q A y := by
  apply le_q
  intro z hz
  have hh := q_le A x ((circle_ker h).add hz)
  rwa [show x - (x-y+z) = y-z by abel] at hh

lemma cont_q (A : Mat n) : Continuous (q A) := by
  have he : Continuous (eImage A) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
      (continuous_const.matrix_mulVec continuous_id)
  exact ((Metric.continuous_infDist_pt (lat A)).comp he).pow 2

def Q (A : Mat n) (x : Tor n) : ℝ :=
  q A (Classical.choose (quotient_circle.surjective x))

@[simp] lemma Q_circle (A : Mat n) (x : Vec n) : Q A (circle x) = q A x := by
  have hh := Classical.choose_spec (quotient_circle.surjective (circle x))
  exact le_antisymm (q_fiber_le A hh) (q_fiber_le A hh.symm)

lemma cont_Q (A : Mat n) : Continuous (Q A) := by
  apply quotient_circle.isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def, Q_circle] using cont_q A

def M (A : Mat n) : ℝ := ∫ x, Q A x ∂μ n

lemma Q_integrable (A : Mat n) : Integrable (Q A) (μ n) :=
  (cont_Q A).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Inhomogeneous
end
