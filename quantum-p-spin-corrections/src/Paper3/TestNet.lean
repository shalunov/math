module

public import Paper3.FiniteTests
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Interp Thermo
variable {μ : Measure Loop} [IsFiniteMeasure μ] {δ : ℝ}
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {φ : Loop → X}

def Test (f : X → ℝ) := (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f

theorem mean_error (hm : 0 < μ.real Set.univ) {F f : Loop → ℝ}
    (hF : B F) (hf : B f) {A : Set Loop} (ha : MeasurableSet A)
    (ht : μ.real A < δ*μ.real Set.univ)
    (hle : ∀ w, F w-f w ≤ 4*δ+A.indicator (fun _ => (2:ℝ)) w) :
    avg μ F ≤ avg μ f + 6*δ := by
  have hh := integral_mono ((hF.int μ).sub (hf.int μ))
    ((integrable_const _).add ((integrable_const _).indicator ha)) hle
  simp only [Pi.sub_def,Pi.add_def] at hh
  rw [integral_sub (hF.int μ) (hf.int μ),
    integral_add (integrable_const _) ((integrable_const _).indicator ha),
    integral_indicator ha,setIntegral_const,integral_const,smul_eq_mul,smul_eq_mul] at hh
  rw [avg,avg,← sub_le_iff_le_add',← sub_div,div_le_iff₀ hm]
  linarith

theorem test_net (hm : 0 < μ.real Set.univ) (hφ : Measurable φ) (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (F : ι → Loop → ℝ),
      (∀ i, B (F i)) ∧ ∀ f : X → ℝ, Test f → ∃ i,
        (∀ w, f (φ w) ≤ F i w) ∧ avg μ (F i) ≤ avg μ (f ∘ φ)+6*δ := by
  obtain ⟨j,x,k,hj,hx,ht⟩ := finite_cells hm hφ hδ
  obtain ⟨s,hs,hf,hc⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).finite_cover_balls hδ
  let _ := hf.fintype
  obtain ⟨a,ha,_⟩ := Set.mem_iUnion₂.mp
    (hc (show (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 by constructor <;> norm_num))
  let _ : Nonempty s := ⟨⟨a,ha⟩⟩
  let G (i : Fin k → s) (m : ℕ) := if h : m < k then (i ⟨m,h⟩).val+2*δ else 1
  let F (i : Fin k → s) (w : Loop) := G i (j w)
  have hF (i) : B (F i) := by
    refine B.of_bound ((measurable_of_countable (G i)).comp hj) (c:=1+2*δ) ?_
    intro w
    change |G i (j w)| ≤ _
    unfold G
    split
    next h =>
      exact (abs_add_le _ _).trans
        (add_le_add (abs_le.mpr (hs (i ⟨j w,h⟩).property)) (abs_of_pos (by positivity)).le)
    rw [abs_one]; linarith
  refine ⟨Fin k → s,inferInstance,inferInstance,F,hF,?_⟩
  intro f hh
  have hz (m : Fin k) : ∃ a : s, |f (x m)-a.val| ≤ δ := by
    obtain ⟨b,hb,hb'⟩ := Set.mem_iUnion₂.mp (hc (abs_le.mp (hh.1 (x m))))
    exact ⟨⟨b,hb⟩,(Real.dist_eq _ _ ▸ Metric.mem_ball.mp hb' : |f (x m)-b| < δ).le⟩
  choose i hi using hz
  let A := {w | k ≤ j w}
  have ha' : MeasurableSet A := measurableSet_le measurable_const hj
  have hb : B (f ∘ φ) := B.of_bound (hh.2.continuous.measurable.comp hφ) fun w => hh.1 _
  have he (w) : f (φ w) ≤ F i w ∧ F i w - f (φ w) ≤ 4*δ+A.indicator (fun _ => (2:ℝ)) w := by
    have hv := abs_le.mp (hh.1 (φ w))
    by_cases hl : j w < k
    · have hd := hh.2.dist_le_mul (φ w) (x (j w))
      rw [Real.dist_eq,NNReal.coe_one,one_mul] at hd
      have hd' := abs_le.mp (hd.trans (hx w).le)
      have hi' : |f (x (j w))-(i ⟨j w,hl⟩).val| ≤ δ := hi ⟨j w,hl⟩
      simp only [F,G,dif_pos hl,Set.indicator_of_notMem (show w ∉ A from not_le.mpr hl)]
      constructor <;> linarith [(abs_le.mp hi').1,(abs_le.mp hi').2]
    simp only [F,G,dif_neg hl,Set.indicator_of_mem (show w ∈ A from le_of_not_gt hl)]
    constructor <;> linarith
  exact ⟨i,fun w => (he w).1,mean_error hm (hF i) hb ha' ht (fun w => (he w).2)⟩
end Paper3.Cut
