module
public import IU1183HilbertFrame
import Mathlib.Analysis.Normed.Module.Convex
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
open scoped Cardinal lp ENNReal Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 1600000
universe u v
namespace HilbertApprox

variable {D : Type v} [TopologicalSpace D]
  {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The first untouched block carries a marker of at least half the
scale. Every later block continues to point in the same direction. -/
def Marked (y : Blocks H) (v : H) (a : ℝ) : Prop :=
  ∃ k : ℕ, ∀ j : ℕ, k < j → ∃ c : ℝ, a * (1/2:ℝ)^(j-k) ≤ c ∧ y j = c • v

theorem marked_approx (b : D → H) (cb : Continuous b) (hu : ∀ x, ‖b x‖ = 1)
    (f : D → Blocks H) (hf : Continuous f)
    (a : Blocks H → ℝ) (ca : Continuous a) (pa : ∀ y, 0 < a y) :
    ∃ g : D → Blocks H, Continuous g ∧
      (∀ x, dist (f x) (g x) ≤ 3 * a (f x)) ∧
      (∀ x, Marked (g x) (b x) (a (f x))) := by
  obtain ⟨t,ct,pt,ht⟩ := cutoff a ca pa
  choose T cT hT eT using tail_map b cb hu
  let F (n : ℕ) (x : D) := trimH n (f x) + a (f x) • T n x
  have cF (n) : Continuous (F n) :=
    ((trimH_cont n).comp hf).add ((ca.comp hf).smul (cT n))
  have near (x : D) (n : ℕ) (h : t (f x) < n + (1:ℝ)) :
      F n x ∈ closedBall (f x) (3 * a (f x)) := by
    apply mem_closedBall'.mpr
    refine (dist_triangle (f x) (trimH n (f x)) (F n x)).trans ?_
    unfold F
    rw [dist_self_add_right,norm_smul_of_nonneg (pa _).le]
    linarith [ht (f x) n h,mul_le_mul_of_nonneg_left (hT n x) (pa (f x)).le]
  have late (x : D) (j n : ℕ) (h : n ≤ j) :
      F n x j = (a (f x) * (1/2:ℝ)^(j-n)) • b x := by
    change trimH n (f x) j + a (f x) • T n x j = _
    rw [trimH_apply,ite_eq_right (not_lt.mpr h),zero_add,eT _ _ _ h,mul_smul]
  obtain ⟨g,cg,hg⟩ := polygon F cF (t ∘ f) (ct.comp hf) (fun x => pt _)
  refine ⟨g,cg,?_,?_⟩
  · intro x
    obtain ⟨n,hn,r,hr,he⟩ := hg x
    change t (f x) < n + (1:ℝ) at hn
    have hm : t (f x) < ((n+1:ℕ):ℝ) + 1 := by push_cast; linarith
    rw [he]
    exact mem_closedBall'.mp ((convex_closedBall (f x) (3 * a (f x)))
      (near x n hn) (near x (n+1) hm) (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _))
  intro x
  obtain ⟨n,_,r,hr,he⟩ := hg x
  refine ⟨n,fun j hj => ?_⟩
  let A := a (f x) * (1/2:ℝ)^(j-n)
  let B := a (f x) * (1/2:ℝ)^(j-(n+1))
  have hab : A ≤ B := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (pa _).le
  refine ⟨(1-r) * A + r * B,?_,?_⟩
  · change A ≤ _
    linarith [mul_le_mul_of_nonneg_left hab hr.1]
  rw [he]
  change (1-r) • F n x j + r • F (n+1) x j = _
  rw [late _ _ _ hj.le,late _ _ _ hj,← mul_smul,← mul_smul,← add_smul]

#print axioms marked_approx
end HilbertApprox
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
