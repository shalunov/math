module
public import SKTJetLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def logDraw (μ : Measure P) (d : ℝ) (f : P → ℝ) :=
  if d=0 then ∫ x, f x ∂μ else Real.log (∫ x, Real.exp (d*f x) ∂μ)/d

theorem log_draw_cap (a : lightLog μ f) (h : 0 ≤ d) :
    logDraw μ d f ≤ B ↔ logCap μ d f B := by
  unfold logDraw logCap
  split_ifs with e
  · rfl
  rw [div_le_iff₀ (h.lt_of_ne (Ne.symm e)),mul_comm B,
    Real.log_le_iff_le_exp (integral_exp_pos (a.2 d))]

theorem log_draw_order (a : lightLog μ f) (h : 0 ≤ p) (v : p ≤ d) :
    logDraw μ p f ≤ logDraw μ d f :=
  (log_draw_cap a h).mpr (log_cap_mono a h v ((log_draw_cap a (h.trans v)).mp le_rfl))

theorem log_draw_pair (a : lightLog μ f) (h : d ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) ≤ logDraw μ d f ∧
    Real.exp (logDraw μ d f) ≤ ∫ x, Real.exp (f x) ∂μ := by
  have j := log_draw_order a h.1 h.2
  have e : Integrable (fun x => Real.exp (f x)) μ := by simpa using a.2 1
  have m : logDraw μ 1 f = Real.log (∫ x, Real.exp (f x) ∂μ) := by simp [logDraw]
  rw [m] at j
  exact ⟨by simpa only [logDraw, if_true] using log_draw_order a le_rfl h.1,(Real.exp_le_exp.mpr j).trans_eq
    (Real.exp_log (integral_exp_pos e))⟩

theorem jet_average {x : ℝ} {v : P → ℝ} (hv : Measurable v) (b : ∀ y, |v y| ≤ 1)
    (p : d ∈ Set.Icc (0:ℝ) 1)
    (e : ∀ t : ℝ, |t| ≤ 1 → ∃ f : P → ℝ, Tame f ∧ F (x+t)-F x = logDraw μ d f ∧
      ∀ y, v y*t ≤ f y ∧ Real.exp (f y) ≤ 1 + v y*t + jetError t) :
    heatJet F x (∫ y, v y ∂μ) := by
  have i : Integrable v μ := tame_int ⟨hv,1,b⟩
  refine ⟨?_,fun t h => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C:=1) (Eventually.of_forall fun y =>
      by rw [Real.norm_eq_abs]; exact b y)).trans_eq (by simp)
  obtain ⟨f,⟨a,c,r⟩,w,j⟩ := e t h
  have l := light_dom (B:=c) (light_const μ 0) a (by simpa using r)
  obtain ⟨u,vv⟩ := log_draw_pair l p
  rw [w]
  constructor
  · rw [← integral_mul_const]
    exact (integral_mono (i.mul_const t) (light_int l) (fun y => (j y).1)).trans u
  have s : Integrable (fun y => Real.exp (f y)) μ := by simpa using l.2 1
  have w₀ : Integrable (fun y => 1+v y*t) μ := (integrable_const _).add (i.mul_const t)
  have a₀ := integral_mono (g:=fun y => 1+v y*t+jetError t) s
    (w₀.add (integrable_const _)) (fun y => (j y).2)
  rw [integral_add w₀ (integrable_const _),integral_add (integrable_const _) (i.mul_const t),
    integral_mul_const] at a₀
  simpa using vv.trans a₀

-- REPORTS
end SK
end
end
#check SK.log_draw_cap
#print axioms SK.log_draw_cap
#check SK.log_draw_order
#print axioms SK.log_draw_order
#check SK.log_draw_pair
#print axioms SK.log_draw_pair
#check SK.jet_average
#print axioms SK.jet_average
