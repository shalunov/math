module
public import SKMarkedSupport

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}
variable {J Y : Kern} {u v : ℝ}

theorem ordered_centers (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (a : D ∈ optimizerSet β F (K + u • J)) (b : Y ∈ optimizerSet β F (K + v • J))
    (e : u < v) : inner ℝ D J ≤ inner ℝ Y J := by
  have p := contact_compare hg hb h (K:=K+u • J) (D:=D) a (K+v • J)
  have q := contact_compare hg hb h (K:=K+v • J) (D:=Y) b (K+u • J)
  rw [add_sub_add_left_eq_sub,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at p q
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linarith

theorem slope_interval (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (a : D ∈ optimizerSet β F K) (b : Y ∈ optimizerSet β F (K + u • J)) (e : 0 < u) :
    slope (fun t : ℝ => envelope β F (K + t • J)) 0 u ∈ Icc (inner ℝ D J) (inner ℝ Y J) := by
  have p := contact_compare hg hb h (K:=K) (D:=D) a (K+u • J)
  have q := contact_compare hg hb h (K:=K+u • J) (D:=Y) b K
  rw [← sub_sub,sub_self,zero_sub,inner_neg_right,real_inner_smul_right] at p
  rw [add_sub_cancel_left,real_inner_smul_right] at q
  simp only [slope_def_field,zero_smul,add_zero,sub_zero,Set.mem_Icc,le_div_iff₀ e,div_le_iff₀ e]
  constructor <;> linarith

theorem right_slope (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K J : Kern) :
    ∃ D ∈ optimizerSet β F K,
      (∀ Y ∈ optimizerSet β F K, inner ℝ Y J ≤ inner ℝ D J) ∧
      HasDerivWithinAt (fun t : ℝ => envelope β F (K + t • J)) (inner ℝ D J) (Ioi 0) 0 := by
  let u : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hu (n) : 0 < u n := by unfold u;positivity
  have a : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have l : Tendsto (fun j => K + u j • J) atTop (𝓝 K) := by simpa using (a.smul_const J).const_add K
  choose v q using fun j => all_marks_attain hg hb h (K + u j • J)
  obtain ⟨D,φ,_,c,e⟩ := perturbed_subseq hg hb h l q
  have y : Tendsto (fun i => inner ℝ (v (φ i)) J) atTop (𝓝 (inner ℝ D J)) :=
    c.inner tendsto_const_nhds
  refine ⟨D,e,fun Y b => ge_of_tendsto' y fun i => ?_,?_⟩
  · exact (slope_interval hg hb h b (Y:=v (φ i)) (J:=J) (q _) (hu (φ i))).1.trans
      (slope_interval hg hb h (D:=Y) b (Y:=v (φ i)) (J:=J) (q _) (hu (φ i))).2
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨Y,b⟩ := all_marks_attain hg hb h (K + t • J)
    exact hx.trans_le (slope_interval hg hb h (D:=D) (K:=K) e (Y:=Y) (J:=J) b
      (show 0 < t from ht.1)).1
  · intro x hx
    obtain ⟨i,hi⟩ := (y.eventually (gt_mem_nhds hx)).exists
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (hu (φ i)))] with t ht jt
    obtain ⟨Y,b⟩ := all_marks_attain hg hb h (K + t • J)
    exact ((slope_interval hg hb h (D:=D) (K:=K) e (Y:=Y) (J:=J) b
      (show 0 < t from ht.1)).2.trans (ordered_centers hg hb h (K:=K) (J:=J)
        (D:=Y) (Y:=v (φ i)) b (q _) (show t < u (φ i) from jt))).trans_lt hi


theorem left_slope (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K J : Kern) :
    ∃ D ∈ optimizerSet β F K,
      (∀ Y ∈ optimizerSet β F K, inner ℝ D J ≤ inner ℝ Y J) ∧
      HasDerivWithinAt (fun t : ℝ => envelope β F (K + t • J)) (inner ℝ D J) (Iio 0) 0 := by
  obtain ⟨D,d,m,r⟩ := right_slope hg hb h K (-J)
  refine ⟨D,d,fun Y y => by simpa only [inner_neg_right,neg_le_neg_iff] using m Y y,?_⟩
  have p : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Iio 0) 0 :=
    (hasDerivAt_id' _).neg.hasDerivWithinAt
  have q : HasDerivWithinAt (fun t : ℝ => envelope β F (K + t • (-J)))
      (inner ℝ D (-J)) (Ioi 0) (-0) := by simpa using r
  have t := q.comp 0 p (fun t e => show 0 < -t from neg_pos.mpr (show t < 0 from e))
  simpa [Function.comp_def,inner_neg_right] using t

theorem probe_from_pressure (hg : 0 ≤ Γ) (hb : 0 < β) (w : ℝ) :
    let F := physicalF Γ β
    let P := fun t : ℝ => envelope β F (t • probeMark hb w)
    ∃ D ∈ optimizerSet β F 0, FromRight β F (probeMark hb w) D ∧
      (∀ Y ∈ optimizerSet β F 0, oscProbe β Y w ≤ oscProbe β D w) ∧
      HasDerivWithinAt P (oscProbe β D w) (Ioi 0) 0 ∧
      ∀ t, Tendsto (fun n => physicalPressure n Γ β (t • probeMark hb w)) atTop (𝓝 (P t)) := by
  have h := physicalF_exact hg hb
  obtain ⟨D,r,e,u⟩ := original_probe_optimizers hg hb h w
  obtain ⟨Y,y,m,l⟩ := right_slope hg hb h 0 (probeMark hb w)
  have q : inner ℝ Y (probeMark hb w) = oscProbe β D w := by
    apply le_antisymm
    · rw [probe_pair]
      exact u Y y
    · rw [← probe_pair hb]
      exact m D e
  exact ⟨D,e,r,u,by simpa only [zero_add,q] using l,fun t => marked_pressure_limit hg hb h _⟩

-- REPORTS
end SK
end
end
#check SK.ordered_centers
#print axioms SK.ordered_centers
#check SK.slope_interval
#print axioms SK.slope_interval
#check SK.right_slope
#print axioms SK.right_slope
#check SK.left_slope
#print axioms SK.left_slope
#check SK.probe_from_pressure
#print axioms SK.probe_from_pressure
