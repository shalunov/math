module
public import SKParameterBox

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def boxGain (Γ β γ : ℝ) (X : Kern) (n : ℕ) := ∫ a, tensorGain n Γ β γ X a ∂boxLaw

theorem tensor_box_int (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ∈ Set.Icc (0:ℝ) (1/2)) (X : Kern) :
    Integrable (tensorGain n Γ β γ X) boxLaw := by
  let I := (Fin.castAdd 1 : Fin n → Fin (n+1))
  let J := (id : Fin (n+1) → Fin (n+1))
  let K := (id : Fin n → Fin n)
  have v : Integrable (fun a => jointMean Γ β γ X I a - jointMean Γ β γ X J a) boxLaw := by
    refine (integrable_const (16*(n:ℝ)^(2*γ-1))).mono'
      ((joint_mean_meas hg hb γ X I).sub (joint_mean_meas hg hb γ X J)).aestronglyMeasurable ?_
    filter_upwards [box_support] with a ha
    rw [Real.norm_eq_abs]
    exact retained_cost hg hb hn h ha X
  have w := joint_fresh_int hg hb (Nat.succ_pos n) γ X
  have y : Integrable (jointMean Γ β γ X I) boxLaw := by
    simpa only [J,Pi.add_def,sub_add_cancel] using v.add w
  refine (((y.sub (joint_fresh_int hg hb hn γ X)).add
    (integrable_const (β^2/(4*((n:ℝ)+1)))))).congr ?_
  filter_upwards [box_support] with a ha
  exact (tensor_gain_fubini hg hb hn γ ha X).2.symm

theorem box_gain_cost (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ∈ Set.Icc (0:ℝ) (1/2)) (X : Kern) :
    |boxGain Γ β γ X n - (boxTotal Γ β γ X (n+1) - boxTotal Γ β γ X n) -
      β^2/(4*((n:ℝ)+1))| ≤ 16*(n:ℝ)^(2*γ-1) := by
  let c := β^2/(4*((n:ℝ)+1))
  have u := joint_fresh_int hg hb (Nat.succ_pos n) γ X
  have v := joint_fresh_int hg hb hn γ X
  have w := tensor_box_int hg hb hn h X
  have t := integral_sub (w.sub (u.sub v)) (integrable_const c)
  simp only [Pi.sub_apply,integral_const,probReal_univ,one_smul] at t
  rw [integral_sub w (show Integrable (fun a => jointMean Γ β γ X (id : Fin (n+1) → _) a -
    jointMean Γ β γ X (id : Fin n → _) a) boxLaw from u.sub v), integral_sub u v] at t
  unfold boxTotal boxGain
  rw [← t,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=16*(n:ℝ)^(2*γ-1)) ?_).trans_eq (by simp)
  filter_upwards [box_support] with a ha
  rw [Real.norm_eq_abs]
  exact tensor_gain_cost hg hb hn h ha X

theorem gain_telescope (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) (X : Kern) :
    Tendsto (fun n => boxGain Γ β γ X n - (boxTotal Γ β γ X (n+1) - boxTotal Γ β γ X n))
      atTop (𝓝 0) := by
  have z := ((tendsto_rpow_neg_atTop (show 0 < 1-2*γ by linarith [h.2])).comp
    tendsto_natCast_atTop_atTop).const_mul 16
  rw [mul_zero,show -(1-2*γ) = 2*γ-1 by ring] at z
  have t : Tendsto (fun n : ℕ => β^2/(4*((n:ℝ)+1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_atTop_mono (fun n : ℕ =>
      show (n:ℝ) ≤ n+1 by simp) tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  have r : Tendsto (fun n => boxGain Γ β γ X n - (boxTotal Γ β γ X (n+1) -
      boxTotal Γ β γ X n) - β^2/(4*((n:ℝ)+1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ z
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs]
    exact box_gain_cost hg hb hn ⟨by linarith [h.1],h.2.le⟩ X
  simpa only [sub_add_cancel,add_zero] using r.add t

-- REPORTS
end SK
end
end
#check SK.tensor_box_int
#print axioms SK.tensor_box_int
#check SK.box_gain_cost
#print axioms SK.box_gain_cost
#check SK.gain_telescope
#print axioms SK.gain_telescope
