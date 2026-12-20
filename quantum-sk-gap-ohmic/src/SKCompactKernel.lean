module
public import SKRegular

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

abbrev CompactX := ↥(Set.Icc (0:ℝ) 1)
def ratioK (x t : ℝ) : ℝ := (x ^ t + x ^ (1-t)) / (1+x)
def testK (t : ℝ) (x : CompactX) := ratioK x.val t

theorem testK_cont {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : Continuous (testK t) := by
  exact ((continuous_subtype_val.rpow_const (fun _ => Or.inr h.1)).add
    (continuous_subtype_val.rpow_const (fun _ => Or.inr (sub_nonneg.mpr h.2)))).div
    (continuous_const.add continuous_subtype_val) fun x => (add_pos_of_pos_of_nonneg
      one_pos x.property.1).ne'

theorem testK_joint {t : ℝ} (h : t ∈ Set.Ioo (0:ℝ) 1) (x : CompactX) :
    ContinuousAt (fun p : ℝ × CompactX => testK p.1 p.2) (t,x) := by
  have e : ContinuousAt (fun p : ℝ × CompactX => p.2.val) (t,x) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  exact ((e.rpow continuousAt_fst (Or.inr h.1)).add
    (e.rpow (continuousAt_const.sub continuousAt_fst) (Or.inr (sub_pos.mpr h.2)))).div
    (continuousAt_const.add e) (add_pos_of_pos_of_nonneg one_pos x.property.1).ne'

theorem power_frac {d : ℝ} (hd : 0 < d) (m j : ℕ) :
    (d ^ oddN m) ^ frac m j = d ^ j := by
  rw [← Real.rpow_natCast d (oddN m),← Real.rpow_mul hd.le,frac,
    mul_div_cancel₀ _ (odd_pos m).ne',Real.rpow_natCast]

theorem invert_ratio {d : ℝ} (hd : 0 < d) (t : ℝ) : ratioK d⁻¹ t = ratioK d t := by
  have e (x : ℝ) : (d⁻¹:ℝ)^x = d^(1-x)/d := by
    rw [Real.inv_rpow hd.le,sub_eq_add_neg,Real.rpow_add hd,Real.rpow_one,Real.rpow_neg hd.le]
    field_simp
  rw [ratioK,e,e,sub_sub_cancel,ratioK]
  field_simp
  ring

def foldNode (d : ℝ) (hd : 0 < d) : CompactX :=
  if h : d ≤ 1 then ⟨d,hd.le,h⟩ else
    ⟨d⁻¹,(inv_pos.mpr hd).le,inv_le_one_of_one_le₀ (le_of_not_ge h)⟩

theorem fold_node_value {d : ℝ} (hd : 0 < d) {m j : ℕ} (hj : j ≤ oddN m) :
    testK (frac m j) (foldNode (d ^ oddN m) (pow_pos hd _)) =
      (d ^ j + d ^ (oddN m-j))/(1+d ^ oddN m) := by
  have p := pow_pos hd (oddN m)
  have e (x : ℝ) (h : 0 < x) : testK (frac m j) (foldNode x h) = ratioK x (frac m j) := by
    unfold foldNode
    split
    · rfl
    exact invert_ratio h _
  rw [e,ratioK,← frac_diff hj,power_frac hd,power_frac hd]

-- REPORTS
end SK
end
end
#check SK.testK_cont
#print axioms SK.testK_cont
#check SK.testK_joint
#print axioms SK.testK_joint
#check SK.power_frac
#print axioms SK.power_frac
#check SK.invert_ratio
#print axioms SK.invert_ratio
#check SK.fold_node_value
#print axioms SK.fold_node_value
