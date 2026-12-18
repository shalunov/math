module

public import Paper3.QuantumTransfer
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Interp Thermo
variable {μ : Measure Loop} [IsFiniteMeasure μ] {f : Loop → ℝ} {δ : ℝ}

def avg (μ : Measure Loop) (f : Loop → ℝ) := (∫ x, f x ∂μ) / μ.real Set.univ
def sampleAvg (f : Loop → ℝ) (ω : Paths n) := total f ω / n
def excess (μ : Measure Loop) (f : Loop → ℝ) (δ : ℝ) (x : Loop) :=
  f x - (avg μ f + δ)

theorem tilt_drop (hf : B f) (h : (∫ x, f x ∂μ) < 0) :
    ∃ s : ℝ, 0 < s ∧ Interp.Z μ (fun x => s*f x) < μ.real Set.univ := by
  have hr : Regular (fun z x => z*f x) (fun _ => f) := by
    refine ⟨hf.cm,fun _ => hf,fun u w => ?_,?_⟩
    · simpa using (hasDerivAt_id' u).mul_const (f w)
    intro u
    obtain ⟨b,hb,hf'⟩ := hf.bd
    refine ⟨(|u|+1)*b,by positivity,?_⟩
    filter_upwards [((continuous_abs.tendsto u).eventually_le_const
      (by linarith : |u| < |u|+1))] with v hv
    intro x
    rw [abs_mul]
    exact ⟨mul_le_mul hv (hf' x) (abs_nonneg _) (by positivity),
      (hf' x).trans (le_mul_of_one_le_left hb (by simp))⟩
  have hd := (derivative_Z μ hr 0).tendsto_slope_zero_right
  have hi : I μ (fun x => 0*f x) f < 0 := by simpa [I] using h
  obtain ⟨s,hs,ht⟩ := ((hd.eventually_lt_const hi).and
    (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0))).exists
  have hp : 0 < s := ht
  rw [zero_add,smul_eq_mul] at hs
  have he : Interp.Z μ (fun x => 0*f x) = μ.real Set.univ := by simp [Interp.Z]
  rw [he] at hs
  exact ⟨s,hp,sub_neg.mp (neg_of_mul_neg_right hs (inv_pos.mpr hp).le)⟩

theorem indicator_bound (f : Loop → ℝ) (s : ℝ) (n : ℕ) :
    (∫ ω : Paths n, Real.exp (s*total f ω) ∂law μ n) =
      (Interp.Z μ (fun x => s*f x))^n := by
  simp_rw [total,mul_sum,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun x => Real.exp (s*f x))]
  simp [Interp.Z]

theorem test_tail (hm : 0 < μ.real Set.univ) (hf : B f) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      (law μ n).real {ω | avg μ f+δ ≤ sampleAvg f ω} ≤
        Real.exp (n*(Real.log (μ.real Set.univ)-c)) := by
  let F := excess μ f δ
  have hF : B F := hf.sub (B.const _)
  have hi : (∫ x, F x ∂μ) < 0 := by
    unfold F excess
    rw [integral_sub (hf.int μ) (integrable_const _),integral_const,smul_eq_mul,
      mul_add,avg,mul_div_cancel₀ _ hm.ne']
    linarith [mul_pos hm hδ]
  obtain ⟨s,hs,hz⟩ := tilt_drop hF hi
  have hp := positive μ hm (hF.cm s)
  refine ⟨_,sub_pos.mpr (Real.log_lt_log hp hz),?_⟩
  intro n hn
  rw [sub_sub_cancel,Real.exp_nat_mul,Real.exp_log hp,← indicator_bound F s n]
  have hg := ((total_B hF n).cm s).es.int (law μ n)
  let E := {ω : Paths n | avg μ f+δ ≤ sampleAvg f ω}
  have he : MeasurableSet E := measurableSet_le measurable_const ((total_B hf n).meas.div_const n)
  refine le_trans ?_ (setIntegral_le_integral (s:=E) hg (ae_of_all _ fun _ => (Real.exp_pos _).le))
  have h₁ : (law μ n).real E = ∫ _ in E, (1:ℝ) ∂law μ n := by simp
  rw [show {ω : Paths n | avg μ f+δ ≤ sampleAvg f ω} = E from rfl,h₁]
  apply setIntegral_mono_on (integrable_const _).integrableOn hg.integrableOn he
  intro ω hω
  apply Real.one_le_exp_iff.mpr
  apply mul_nonneg hs.le
  have hh := (le_div_iff₀ (by positivity : (0:ℝ)<n)).mp
    (show avg μ f+δ ≤ total f ω / n from hω)
  unfold F total excess
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)]
  exact sub_nonneg.mpr hh
end Paper3.Cut
