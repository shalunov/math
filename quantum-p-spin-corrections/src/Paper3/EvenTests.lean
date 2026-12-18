module

public import Paper3.TurnLaw
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
def negateCode (y : ℕ → ℝ) (j : ℕ) := if j = 0 then 1-y 0 else y j

theorem negate_code (x : Loop) : negateCode (code x) = code (reflect x) := by
  funext j
  match j with
  | 0 => cases hx : x.1 <;> norm_num [negateCode,code,reflect,hx]
  | 1 | _+2 => rfl

theorem negate_test {f : (ℕ → ℝ) → ℝ} (hf : Test f) : Test (f ∘ negateCode) := by
  have he : Isometry negateCode := by
    apply Isometry.of_dist_eq
    intro x y
    rw [PiCountable.dist_eq_tsum,PiCountable.dist_eq_tsum]
    apply tsum_congr
    intro i
    cases i
    · simp [negateCode,Real.dist_eq,abs_sub_comm]
      ring_nf
    rfl
  exact ⟨fun _ => hf.1 _,by simpa using hf.2.comp he.lipschitz⟩

omit [IsProbabilityMeasure μ] in
theorem avg_reverse (hs : Symmetric μ) (hf : B f) :
    avg μ (f ∘ reflect) = avg μ f := by
  have hh := integral_map (μ:=μ) flip_meas.aemeasurable hf.meas.aestronglyMeasurable
  rw [hs.map_eq] at hh
  exact congrArg (fun x => x / μ.real Set.univ) hh.symm

def evenPart (f : Loop → ℝ) (x : Loop) := (f x + f (reflect x))/2

theorem even_B (hf : B f) : B (evenPart f) := by
  obtain ⟨c,_,hc⟩ := hf.bd
  apply B.of_bound ((hf.meas.add (hf.meas.comp flip_meas)).div_const 2) (c:=c)
  intro x
  rw [Pi.add_apply,Function.comp_apply,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith [abs_add_le (f x) (f (reflect x)),hc x,hc (reflect x)]

theorem total_even (f : Loop → ℝ) (w : Paths n) :
    total (evenPart f) w = (total f w + total f (reverseAll w))/2 := by
  simp only [total,evenPart,reverseAll,Function.comp_apply,← sum_div,sum_add_distrib]

theorem turn_even (f : Loop → ℝ) (w : Paths n) (s : Spin n) :
    total (evenPart f) (turns s w) = total (evenPart f) w := by
  apply sum_congr rfl
  intro i _
  unfold turns
  split
  · rfl
  simp [evenPart,involution _,add_comm]

omit [IsProbabilityMeasure μ] in
theorem hull_test (hs : Symmetric μ) {f : (ℕ → ℝ) → ℝ} (hf : Test f)
    {w : Paths n} (hw : w ∈ hull (blBall μ code r n)) :
    |total (evenPart (f ∘ code)) w - n*avg μ (f ∘ code)| ≤ n*r := by
  obtain ⟨s,u,hu,h⟩ := hw
  have hb : B (f ∘ code) := B.of_bound (hf.2.continuous.measurable.comp code_meas) fun _ => hf.1 _
  have he : avg μ ((f ∘ negateCode) ∘ code) = avg μ (f ∘ code) := by
    rw [← avg_reverse hs hb]
    congr 1
    funext x
    simp only [Function.comp_apply,negate_code]
  have h₁ := abs_le.mp (h f hf)
  have h₂ := abs_le.mp (h _ (negate_test hf))
  simp only [he] at h₂
  rw [← turn_even _ w s,total_even]
  simp only [total,reverseAll,Function.comp_apply,negate_code] at h₁ h₂ ⊢
  have hm := mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg n)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Paper3.Lap
