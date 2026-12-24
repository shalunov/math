import IUMarkedExhaustionMetricStock
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Isometry
namespace InvariantsUniversality.MarkedFreeze.Submeasure
open Set Filter Function Topology TopologicalSpace
open scoped Classical
noncomputable section
universe u v
namespace Exhausted
variable (M : ExhaustionMass) (A : Type u) [Group A]

def pointwiseSubgroup : Subgroup (ℕ → A) where
  carrier := {f | M.Exh (Supp f)}
  one_mem' := M.exh_finite (show (Supp (1 : ℕ → A)).Finite by
    have h : Supp (1 : ℕ → A)=∅ := by ext i; simp
    rw [h]
    exact finite_empty)
  mul_mem' := by
    intro x y hx hy
    refine M.exh_mono (show Supp (x*y) ⊆ Supp x ∪ Supp y from ?_) (M.exh_union hx hy)
    intro i hi
    by_cases h : x i=1
    · exact Or.inr (fun hy=>hi (by simp [Pi.mul_apply,h,hy]))
    · exact Or.inl h
  inv_mem' := by
    intro x hx
    refine M.exh_mono (show Supp x⁻¹ ⊆ Supp x from ?_) hx
    intro i hi h
    exact hi (by simp [Pi.inv_apply,show x i=1 from h])

instance : Group (Exhausted M A) := by
  change Group (pointwiseSubgroup M A)
  infer_instance

variable {A}
@[simp] theorem one_val (i : ℕ) : (1 : Exhausted M A).val i=1 := rfl
@[simp] theorem mul_val (x y : Exhausted M A) (i : ℕ) :
    (x*y).val i=x.val i*y.val i := rfl
@[simp] theorem inv_val (x : Exhausted M A) (i : ℕ) : x⁻¹.val i=(x.val i)⁻¹ := rfl

theorem dist_mul_left (g x y : Exhausted M A) : dist (g*x) (g*y)=dist x y := by
  simp only [dist_def,delta]
  congr 1
  ext i
  simp [mul_val]

theorem dist_mul_right (g x y : Exhausted M A) : dist (x*g) (y*g)=dist x y := by
  simp only [dist_def,delta]
  congr 1
  ext i
  simp [mul_val]

theorem inv_isometry : Isometry (Inv.inv : Exhausted M A → Exhausted M A) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [dist_def,delta]
  congr 1
  ext i
  simp [inv_val]

theorem mul_dist_le (x y x' y' : Exhausted M A) :
    dist (x*y) (x'*y') ≤ dist x x' + dist y y' := by
  have h := dist_triangle (x*y) (x'*y) (x'*y')
  rw [dist_mul_left,dist_mul_right] at h
  exact h

instance installedExhaustionTopologicalGroup : IsTopologicalGroup (Exhausted M A) where
  continuous_mul := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/2,by linarith,?_⟩
    intro q hq
    rw [Prod.dist_eq, max_lt_iff] at hq
    have hle := mul_dist_le M q.1 q.2 p.1 p.2
    linarith [hq.1,hq.2]
  continuous_inv := (inv_isometry (A:=A) M).continuous

theorem coordinate_continuous [TopologicalSpace A] (i : ℕ) :
    Continuous (fun x : Exhausted M A=>x.val i) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  change Tendsto (fun x : Exhausted M A=>x.val i) (𝓝 p) (𝓝 (p.val i))
  refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x:=p.val i))
  have H : Metric.ball p (M.mass {i}) ∈ 𝓝 p := Metric.ball_mem_nhds p (M.positive i)
  filter_upwards [H] with q hq
  exact (delta_small_eq M (show dist q p < M.mass {i} from hq)).symm

variable {B : Type v} [Group B] (f : B→* A)
def conjugate (g : ℕ→B) (x : Exhausted M A) : Exhausted M A :=
  ⟨fun i=>f (g i) * x.val i * (f (g i))⁻¹,
    M.exh_mono (show Supp (fun i=>f (g i) * x.val i * (f (g i))⁻¹) ⊆ Supp x.val from
      fun i hi h=>hi (by simp [show x.val i=1 from h])) x.property⟩

@[simp] theorem conjugate_val (g : ℕ→B) (x : Exhausted M A) (i : ℕ) :
    (conjugate M f g x).val i=f (g i)*x.val i*(f (g i))⁻¹ := rfl

theorem dist_conjugate (g : ℕ→B) (x y : Exhausted M A) :
    dist (conjugate M f g x) (conjugate M f g y)=dist x y := by
  simp only [dist_def,delta]
  congr 1
  ext i
  simp [conjugate_val]

theorem dist_conjugators_le (x : Exhausted M A) (g h : ℕ→B) (n : ℕ)
    (he : ∀ i<n, g i=h i) :
    dist (conjugate M f g x) (conjugate M f h x) ≤ M.mass (Supp x.val ∩ Ici n) := by
  apply M.mono
  intro i hd
  refine ⟨?_,?_⟩
  · intro hx
    apply hd
    simp [show x.val i=1 from hx]
  · change n ≤ i
    apply not_lt.mp
    intro hi
    apply hd
    simp [he i hi]

variable [TopologicalSpace B] [DiscreteTopology B]
theorem conjugate_continuous : Continuous
    (fun p : (ℕ→B) × Exhausted M A => conjugate M f p.1 p.2) := by
  let : MetricSpace (ℕ→B) := PiNat.metricSpace
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := p.2.property (ε/2) (by linarith)
  refine ⟨min (ε/2) ((1/2:ℝ)^n),lt_min (by linarith) (by positivity),?_⟩
  intro q hq
  rw [Prod.dist_eq,max_lt_iff] at hq
  have hg (i : ℕ) (hi : i<n) : q.1 i=p.1 i :=
    PiNat.apply_eq_of_dist_lt (hq.1.trans_le (min_le_right _ _)) hi.le
  have hxy := hq.2.trans_le (min_le_left _ _)
  have hh := (dist_conjugators_le M f p.2 q.1 p.1 n hg).trans_lt hn
  have hd := dist_triangle (conjugate M f q.1 q.2) (conjugate M f q.1 p.2)
    (conjugate M f p.1 p.2)
  rw [dist_conjugate] at hd
  linarith

omit [TopologicalSpace B] [DiscreteTopology B] in
theorem piNat_dist_mul_left (g x y : ℕ→B) :
    @Dist.dist (ℕ→B) PiNat.dist (g*x) (g*y) = @Dist.dist (ℕ→B) PiNat.dist x y := by
  by_cases h : x=y
  · subst y
    rw [PiNat.dist_self,PiNat.dist_self]
  · have h' : g*x≠g*y := by simpa using h
    rw [PiNat.dist_eq_of_ne h',PiNat.dist_eq_of_ne h]
    have he : PiNat.firstDiff (g*x) (g*y) = PiNat.firstDiff x y := by
      apply le_antisymm
      · by_contra! hh
        have e := PiNat.apply_eq_of_lt_firstDiff hh
        exact PiNat.apply_firstDiff_ne h (by simpa using e)
      · by_contra! hh
        have e := PiNat.apply_eq_of_lt_firstDiff hh
        apply PiNat.apply_firstDiff_ne h'
        change g _ * x _ = g _ * y _
        rw [e]
    rw [he]

end Exhausted
end
end InvariantsUniversality.MarkedFreeze.Submeasure

#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.Exhausted.installedExhaustionTopologicalGroup
#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.Exhausted.coordinate_continuous
#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.Exhausted.conjugate_continuous
#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.Exhausted.piNat_dist_mul_left
