module
public import SKDenominatorFloor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem draw_excluding (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern)
    (γ : ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) {e : ℝ} (p : 0 < e)
    (l : tensorGain n Γ β γ X a < physicalF Γ β X + e/2)
    (S : Set (PowerDraw n))
    (b : (4 * Real.exp (-(n:ℝ)) + (powerLaw n).real S) * (e+β^2/2) ≤ e/2) :
    ∃ h : PowerDraw n, h ∉ badPowers n ∧ h ∉ S ∧
      fixedGain Γ β X (commonTilt β γ a h) < physicalF Γ β X + e := by
  by_contra! h
  have i := (tensor_gain_fubini hg hb hn γ ha X).1
  let c := physicalF Γ β X + e
  have t : Integrable (fun z => c-fixedGain Γ β X (commonTilt β γ a z)) (powerLaw n) :=
    (integrable_const c).sub i
  have u := mean_exception (S:=badPowers n ∪ S) t (le_refl (0:ℝ)) (C:=e+β^2/2) (by
    filter_upwards [(common_average hn).1] with z r
    have v : Tame (commonTilt β γ a z) := ⟨common_meas β γ a z,seriesCap γ z,
      fun x => (common_price hn a ha z r β γ x).2⟩
    unfold c
    linarith [gain_floor hg hb hn X v,contact_ring_upper hg hb X])
    (fun z m => sub_nonpos.mpr (h z (fun y => m (Or.inl y)) (fun y => m (Or.inr y))))
  rw [zero_add,integral_sub (integrable_const c) i,integral_const,probReal_univ,one_smul] at u
  have w := u.trans ((mul_le_mul_of_nonneg_right ((measureReal_union_le _ _).trans
    (add_le_add (power_rate hn) le_rfl)) (by positivity)).trans b)
  unfold c at w
  unfold tensorGain at l
  linarith

theorem frequent_restricted (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (X : Kern) {e : ℝ} (p : 0 < e)
    (S : ℕ → Set (ℕ → ℝ)) (s : Tendsto (fun n => boxLaw.real (S n)) atTop (𝓝 0)) :
    ∃ᶠ n in atTop, 0 < n ∧ ∃ a, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) ∧ a ∉ S n ∧
      tensorGain n Γ β γ X a < physicalF Γ β X + e := by
  have v := s.mul_const (e+β^2/2)
  rw [zero_mul] at v
  apply ((gain_frequent hg hb h X (half_pos p)).and_eventually
    ((eventually_gt_atTop 0).and (v.eventually (gt_mem_nhds (half_pos p))))).mono
  rintro n ⟨l,hn,b⟩
  exact ⟨hn,restricted_parameter hg hb hn ⟨by linarith [h.1],h.2.le⟩ X (S n) b.le l⟩

-- REPORTS
end SK
end
end
#check SK.draw_excluding
#print axioms SK.draw_excluding
#check SK.frequent_restricted
#print axioms SK.frequent_restricted
