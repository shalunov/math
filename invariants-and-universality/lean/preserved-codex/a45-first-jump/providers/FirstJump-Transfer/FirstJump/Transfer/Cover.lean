import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Greedy covering for the transported intervals.  The argument prices a
whole cluster immediately at the step when its longest interval is chosen.
This also works for a cluster straddling the end of the interpolation domain. -/
namespace FirstJump.Transfer
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : ℝ} {l r h : ι → ℝ} {v : Ω → ℝ}

def out (c : ℝ) (l r h : ι → ℝ) (i : ι) :=
  Ioo (h i) (h i + c * (r i - l i))

/-- The left endpoints obey both monotonicity and the upper slope bound. -/
def Ordered (c : ℝ) (l h : ι → ℝ) : Prop :=
  ∀ i j, l i ≤ l j → h i ≤ h j ∧ h j - h i ≤ c * (l j - l i)

private theorem cluster (hc : 0 ≤ c) (ho : Ordered c l h) {i j : ι}
    (hi : l i < r i) (hl : r j - l j ≤ r i - l i)
    (hd : ¬ Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))) :
    out c l r h j ⊆ Ioo (h i - c * (r i - l i)) (h i + 2 * c * (r i - l i)) := by
  obtain ⟨z, ⟨a,b⟩, d,e⟩ := not_disjoint_iff.mp hd
  have hw := mul_nonneg hc (sub_nonneg.mpr hi.le)
  have hj := mul_le_mul_of_nonneg_left hl hc
  rintro x ⟨u,w⟩
  rcases le_total (l i) (l j) with t|t
  · obtain ⟨m,s⟩ := ho i j t
    have k := mul_le_mul_of_nonneg_left (show l j - l i ≤ r i - l i by linarith) hc
    constructor <;> linarith
  · obtain ⟨m,s⟩ := ho j i t
    have k := mul_le_mul_of_nonneg_left (show l i - l j ≤ r i - l i by linarith) hc
    constructor <;> linarith

private theorem cluster_cost (hc : 0 ≤ c)
    {E : Set Ω} {i : ι}
    (hq : ENNReal.ofReal (r i - l i) ≤ 2 * μ (E ∩ v ⁻¹' Ioo (l i) (r i))) :
    volume (Ioo (h i - c * (r i - l i)) (h i + 2 * c * (r i - l i))) ≤
      6 * ENNReal.ofReal c * μ (E ∩ v ⁻¹' Ioo (l i) (r i)) := by
  rw [Real.volume_Ioo, show h i + 2 * c * (r i - l i) - (h i - c * (r i - l i)) =
      3 * c * (r i - l i) by ring, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num)]
  norm_num
  exact (mul_le_mul_right hq (3 * ENNReal.ofReal c)).trans (le_of_eq (by ring))

/-- Keep a longest source interval, remove its neighbors, and continue on the
remainder of the measured set.  The recursive budget excludes the part of
the set already charged to the retained interval. -/
theorem greedy_finite (hv : Measurable v) (hc : 0 ≤ c) (ho : Ordered c l h)
    (hi : ∀ i, l i < r i) (s : Finset ι) (E : Set Ω)
    (hq : ∀ i ∈ s, ENNReal.ofReal (r i - l i) ≤ 2 * μ (E ∩ v ⁻¹' Ioo (l i) (r i))) :
    volume (⋃ i ∈ s, out c l r h i) ≤ 6 * ENNReal.ofReal c * μ E := by
  classical
  induction s using Finset.strongInductionOn generalizing E with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨i,his,hmax⟩ := s.exists_max_image (fun i => r i - l i) hs
    let A := v ⁻¹' Ioo (l i) (r i)
    let t := s.filter fun j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))
    have ht : t ⊂ s := by
      refine ⟨Finset.filter_subset _ _, fun f => ?_⟩
      have di := (Finset.mem_filter.mp (f his)).2
      obtain ⟨y,a,b⟩ := exists_between (hi i)
      exact disjoint_left.mp di (show y ∈ Ioo (l i) (r i) from ⟨a,b⟩) ⟨a,b⟩
    have rem := ih t ht (E \ A) (by
      intro j hj
      obtain ⟨js,ds⟩ := Finset.mem_filter.mp hj
      refine (hq j js).trans (mul_le_mul_right (measure_mono ?_) _)
      rintro x ⟨a,b⟩
      exact ⟨⟨a,fun k => disjoint_left.mp ds k b⟩,b⟩)
    let B := Ioo (h i - c * (r i - l i)) (h i + 2 * c * (r i - l i))
    have covers : (⋃ j ∈ s, out c l r h j) ⊆ B ∪ (⋃ j ∈ t, out c l r h j) := by
      intro x hx
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
      by_cases d : Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))
      · exact Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,d⟩,hx⟩)
      exact Or.inl (cluster hc ho (hi i) (hmax _ hj) d hx)
    refine (measure_mono covers).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (cluster_cost (h:=h) hc (hq i his)) rem).trans ?_
    rw [← mul_add, measure_inter_add_sdiff _ (hv measurableSet_Ioo)]

theorem greedy [Countable ι] (hv : Measurable v) (hc : 0 ≤ c) (ho : Ordered c l h)
    (hi : ∀ i, l i < r i) (E : Set Ω)
    (hq : ∀ i, ENNReal.ofReal (r i - l i) ≤ 2 * μ (E ∩ v ⁻¹' Ioo (l i) (r i))) :
    volume (⋃ i, out c l r h i) ≤ 6 * ENNReal.ofReal c * μ E := by
  classical
  let F := fun s : Finset ι => ⋃ i ∈ s, out c l r h i
  have hm : Monotone F := fun _ _ hab _ hx => by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,hab hi,hx⟩
  have hs : (⋃ i, out c l r h i) ⊆ ⋃ s, F s := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨{i},mem_iUnion₂.mpr ⟨i,by simp,hi⟩⟩
  refine (measure_mono hs).trans ?_
  rw [hm.measure_iUnion]
  exact iSup_le fun s => greedy_finite hv hc ho hi s E (fun i _ => hq i)

end
end FirstJump.Transfer
