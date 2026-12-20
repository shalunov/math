module
public import SKDiagonalSelection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def excludedDraws (Γ β γ : ℝ) (X : Kern) (n : ℕ) (u : ℝ) (a : ℕ → ℝ) :=
  {z : PowerDraw n | u < testedFrequency Γ β X (commonTilt β γ a z) u}

def excludedBox (Γ β γ : ℝ) (X : Kern) (n : ℕ) (u : ℝ) :=
  {a : ℕ → ℝ | u < (powerLaw n).real (excludedDraws Γ β γ X n u a)}

theorem two_stage_threshold (β : ℝ) {e : ℝ} (p : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      (4*Real.exp (-(n:ℝ))+d)*(e+β^2/2) ≤ e/2 ∧ d*(e/2+β^2/2) ≤ e/2/2 := by
  let d := e/4/(e+β^2/2)
  have a : d*(e+β^2/2) = e/4 := div_mul_cancel₀ _ (by positivity)
  have r := ((volume_exp_zero one_pos 4).add_const d).mul_const (e+β^2/2)
  simp only [mul_one,zero_add,a] at r
  refine ⟨d,by unfold d;positivity,?_⟩
  have s : 0 < d := by unfold d;positivity
  filter_upwards [r.eventually (gt_mem_nhds (by linarith : e/4 < e/2))] with n y
  exact ⟨y.le,by nlinarith⟩

theorem prevalent_test (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    {e : ℝ} (p : 0 < e) :
    ∃ u : ℝ, 0 < u ∧ ∀ X : Kern, 2*e < ringFree Γ β X - physicalF Γ β X →
      ∃ᶠ n in atTop, boxGain Γ β γ X n < physicalF Γ β X + e/4 ∧
        u < boxLaw.real (excludedBox Γ β γ X n u) := by
  obtain ⟨d,b,t⟩ := two_stage_threshold β p
  obtain ⟨v,q,s⟩ := tested_floor hg hb p
  let u := min v d
  refine ⟨u,lt_min q b,?_⟩
  intro X w
  apply ((gain_frequent hg hb h X (show 0 < e/4 by positivity)).and_eventually
    ((eventually_gt_atTop 0).and t)).mono
  rintro n ⟨y,hn,t1,t2⟩
  refine ⟨y,lt_of_not_ge fun r => ?_⟩
  have z := r.trans (min_le_right ..)
  obtain ⟨a,ha,l,c⟩ := restricted_parameter hg hb hn ⟨by linarith [h.1],h.2.le⟩ X
    (excludedBox Γ β γ X n u) ((mul_le_mul_of_nonneg_right z (by positivity)).trans t2)
    (by linarith)
  have k : (powerLaw n).real (excludedDraws Γ β γ X n u a) ≤ u := le_of_not_gt l
  obtain ⟨g,m,f,i⟩ := draw_excluding hg hb hn X γ ha p c _ ((mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (k.trans (min_le_right ..))) (by positivity)).trans t1)
  have a1 : testedFrequency Γ β X (commonTilt β γ a g) u ≤ u := le_of_not_gt f
  have a2 := s n hn X _ (draw_tame hn β γ ha m) (by
    refine le_trans ?_ (a1.trans (min_le_left ..))
    exact measureReal_mono (fun _ j => (min_le_left v d).trans j) (measure_ne_top _ _))
  linarith

-- REPORTS
end SK
end
end
#check SK.two_stage_threshold
#print axioms SK.two_stage_threshold
#check SK.prevalent_test
#print axioms SK.prevalent_test
