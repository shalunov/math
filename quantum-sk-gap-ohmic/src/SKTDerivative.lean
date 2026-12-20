module
public import SKTHeatLaw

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


theorem terminal_log_draw (Γ β : ℝ) (X : Kern) (q x : ℝ) :
    terminalLog Γ β X q x = logDraw (freeLoops 1 Γ β) 1 (spinExp β X q x) := by
  simp [logDraw,spinExp,terminalLog,expoZ]

theorem terminal_smooth (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ) :
    heatSmooth (terminalLog Γ β X q) := by
  have := free_prob hg hb 1
  intro x
  let V := fun y => spinExp β X q y
  have a (y) := tame_light (freeLoops 1 Γ β) (spin_bounded β X q y)
  let μ := logTilt (freeLoops 1 Γ β) 1 (V x)
  have : IsProbabilityMeasure μ := tilt_normal (a x) 1
  have j : heatJet (terminalLog Γ β X q) x (∫ p, timeMean β 0 p ∂μ) := by
    apply jet_average (mean_tame _ _).1 (mean_abs _ _) (d:=1) ⟨zero_le_one,le_rfl⟩
    intro t ht
    refine ⟨fun p => V (x+t) p - V x p, tame_sub (spin_bounded ..) (spin_bounded ..),?_,?_⟩
    · rw [terminal_log_draw, terminal_log_draw]
      exact tilt_difference (a _) (a x) 1
    intro p
    dsimp only
    rw [show V (x+t) p - V x p = timeMean β 0 p * t from by unfold V spinExp;ring]
    exact ⟨le_rfl,exp_jet (mean_abs _ _ _) ht⟩
  rw [(jet_slope j).deriv]; exact j

def heatDraw (F : ℝ → ℝ) (d s x : ℝ) :=
  logTilt (gaussianReal 0 1) d (fun z => F (x+s*z))

theorem heat_draw_prob (h : controlledLog C F) (d s x : ℝ) :
    IsProbabilityMeasure (heatDraw F d s x) :=
  tilt_normal (heat_light_one h s x) d

theorem heat_draw_jet (h : controlledLog C F) (l : unitSlope F) (a : heatSmooth F)
    (p : d ∈ Set.Icc (0:ℝ) 1) (s x : ℝ) :
    heatJet (massStep d s F) x (∫ z, deriv F (x+s*z) ∂heatDraw F d s x) := by
  have := heat_draw_prob h d s x
  have m (x : ℝ) : Measurable (fun z => F (x+s*z)) := (heat_light_one h s x).1
  apply jet_average (v:=fun z => deriv F (x+s*z))
    ((measurable_deriv _).comp (measurable_const.add (measurable_const.mul measurable_id)))
    (fun _ => (a _).1) p
  intro t ht
  refine ⟨fun z => F (x+t+s*z) - F (x+s*z), ⟨(m _).sub (m _),|t|,?_⟩,?_,?_⟩
  · intro z
    rw [abs_sub_le_iff]
    have u := l (x+t+s*z) (x+s*z)
    have v := l (x+s*z) (x+t+s*z)
    rw [add_sub_add_right_eq_sub,add_sub_cancel_left] at u
    rw [add_sub_add_right_eq_sub,sub_add_cancel_left,abs_neg] at v
    constructor <;> linarith
  · rw [← draw_heat h.1,← draw_heat h.1]
    exact tilt_difference (heat_light_one h _ _) (heat_light_one h _ _) d
  intro z
  dsimp only
  rw [add_right_comm x t]
  exact (a _).2 t ht

theorem heat_draw_mean (h : controlledLog C F) (l : unitSlope F) (a : heatSmooth F)
    (p : d ∈ Set.Icc (0:ℝ) 1) (s x : ℝ) :
    HasDerivAt (massStep d s F) (∫ z, deriv F (x+s*z) ∂heatDraw F d s x) x :=
  jet_slope (heat_draw_jet h l a p s x)

theorem heat_draw_smooth (h : controlledLog C F) (l : unitSlope F) (a : heatSmooth F)
    (p : d ∈ Set.Icc (0:ℝ) 1) (s : ℝ) : heatSmooth (massStep d s F) := by
  intro x
  rw [(heat_draw_mean h l a p s x).deriv]
  exact heat_draw_jet h l a p s x

-- REPORTS
end SK
end
end
#check SK.terminal_log_draw
#print axioms SK.terminal_log_draw
#check SK.terminal_smooth
#print axioms SK.terminal_smooth
#check SK.heat_draw_prob
#print axioms SK.heat_draw_prob
#check SK.heat_draw_jet
#print axioms SK.heat_draw_jet
#check SK.heat_draw_mean
#print axioms SK.heat_draw_mean
#check SK.heat_draw_smooth
#print axioms SK.heat_draw_smooth
