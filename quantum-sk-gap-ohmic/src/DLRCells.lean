module
public import DLRPrior


/-! Cells -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset

variable (g : Grid) (m : ℕ)
def cellP (j : SiteAt g m) := Set.Ico (site g m j-g.step m) (site g m j)
theorem cellShift (j : SiteAt g m) (t : ℝ) :
    t ∈ cellP g m j ↔ t+g.step m ∈ binX g m (g.root m) j := by
  simp only [binX,lagX,siteRoot,sub_zero,cellP,Set.mem_Ico]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem cellUnique {j k : SiteAt g m} {t : ℝ} (u : t ∈ cellP g m j) (v : t ∈ cellP g m k) :
    j = k := binEq g m _ ((cellShift g m _ _).mp u) ((cellShift g m _ _).mp v)

def sampleIndex (t : ℝ) : SiteAt g m := by
  classical
  exact if h : ∃ j, t ∈ cellP g m j then h.choose else g.root m

theorem cellEvent (t : ℝ) : ∀ᶠ m in atTop, t ∈ cellP g m (sampleIndex g m t) := by
  filter_upwards [g.left.eventually (eventually_ge_atTop (-t)),
    g.right.eventually (eventually_ge_atTop (t+1)),g.fine.eventually (gt_mem_nhds zero_lt_one)]
    with k a b c
  have h : ∃ j, t ∈ cellP g k j := by
    simp_rw [cellShift]
    exact hitCell g k (g.root k) (by linarith [g.pos k]) (by linarith)
  rw [sampleIndex,dif_pos h]
  exact h.choose_spec

def sampleTime (t : ℝ) := site g m (sampleIndex g m t)
theorem timeLimit (t : ℝ) : Tendsto (fun m => sampleTime g m t) atTop (𝓝 t) := by
  have h := g.fine.const_add t
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [cellEvent g t] with k e
    exact e.2.le
  · filter_upwards [cellEvent g t] with k e
    exact sub_le_iff_le_add.mp e.1

theorem cellBit (y : PathP) (t : ℝ) :
    ∀ᶠ m in atTop, bitP y (sampleTime g m t) = bitP y t :=
  bitRight y (timeLimit g t) ((cellEvent g t).mono fun _ h => h.2.le)

def meshFn (T : ℝ) (f : ℝ → ℝ) (x : ℝ) := if |x| ≤ T then f x else 0
def quadP (T : ℝ) (f : ℝ → ℝ) := g.step m * ∑ j, meshFn T f (site g m j)
def cellTest (T : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ j, (cellP g m j).indicator (fun _ => meshFn T f (site g m j)) t
theorem cellIntP (T : ℝ) (f : ℝ → ℝ) (j : SiteAt g m) :
    Integrable ((cellP g m j).indicator (fun _ => meshFn T f (site g m j))) volume :=
  (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico

theorem cellSumP (T : ℝ) (f : ℝ → ℝ) : Integrable (cellTest g m T f) :=
  integrable_finsetSum _ (fun j _ => cellIntP g m T f j)

theorem quadIntegral (T : ℝ) (f : ℝ → ℝ) : (∫ t, cellTest g m T f t) = quadP g m T f := by
  unfold cellTest
  rw [integral_finsetSum _ (fun j _ => cellIntP g m T f j),quadP,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [cellP,integral_indicator_const _ measurableSet_Ico,Real.volume_real_Ico,
    sub_sub_cancel,max_eq_left (g.pos m).le,smul_eq_mul]

theorem cellValueP (T : ℝ) (f : ℝ → ℝ) {t : ℝ} {j : SiteAt g m} (h : t ∈ cellP g m j) :
    cellTest g m T f t = meshFn T f (site g m j) := by
  rw [cellTest,sum_eq_single_of_mem j (mem_univ _),Set.indicator_of_mem h]
  intro k _ v
  exact Set.indicator_of_notMem (fun p => v (cellUnique g m p h)) _

def boxP (T C : ℝ) := (Set.Icc (-T-1) (T+1)).indicator (fun _ => C)

theorem boxInt (T C : ℝ) : Integrable (boxP T C) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

theorem cellDomP {T C : ℝ} (u : g.step m ≤ 1) (v : 0 ≤ C) {f : ℝ → ℝ}
    (l : ∀ x, |f x| ≤ C) (t : ℝ) : ‖cellTest g m T f t‖ ≤ boxP T C t := by
  have w : 0 ≤ boxP T C t := by rw [boxP,Set.indicator_apply];split <;> simp [v]
  rw [Real.norm_eq_abs]
  by_cases h : ∃ j, t ∈ cellP g m j
  · obtain ⟨j,r⟩ := h
    rw [cellValueP g m T f r,meshFn]
    split
    · next e =>
      rw [abs_le] at e
      have a : t ∈ Set.Icc (-T-1) (T+1) := by constructor <;> linarith [r.1,r.2,e.1,e.2]
      rw [boxP,Set.indicator_of_mem a]
      exact l _
    · rwa [abs_zero]
  · rw [cellTest,sum_eq_zero (fun j _ => Set.indicator_of_notMem (fun e => h ⟨j,e⟩) _),abs_zero]
    exact w

end Marked
end
end

/-! Quad -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset

variable (g : Grid) {T C : ℝ}
theorem awayEnds (T : ℝ) : ∀ᵐ t ∂volume, |t| ≠ T := by
  apply ae_iff.mpr
  apply Set.Countable.measure_zero
  apply Set.Countable.mono _ (Set.countable_singleton T |>.insert (-T))
  intro x h
  have e : |x| = T := not_not.mp h
  rcases abs_choice x with v|v
  · exact Or.inr (e.symm.trans v).symm
  · exact Or.inl (by linarith)

theorem quadLimit (T : ℝ) {f : ℕ → ℝ → ℝ} {v : ℝ → ℝ} (z : 0 ≤ C)
    (h : ∀ᶠ m in atTop, ∀ x, |f m x| ≤ C)
    (l : ∀ t, Tendsto (fun m => f m (sampleTime g m t)) atTop (𝓝 (v t))) :
    Tendsto (fun m => quadP g m T (f m)) atTop (𝓝 (∫ t, meshFn T v t)) := by
  simp_rw [← quadIntegral]
  apply tendsto_integral_filter_of_dominated_convergence (boxP T C)
    (Eventually.of_forall fun k => (cellSumP g k T (f k)).1) _ (boxInt _ _)
  · filter_upwards [awayEnds T] with t e
    have m : ∀ᶠ k in atTop, cellTest g k T (f k) t = meshFn T (f k) (sampleTime g k t) := by
      filter_upwards [cellEvent g t] with k b
      rw [cellValueP g k T _ b]; rfl
    rcases lt_or_gt_of_ne e with a|a
    · rw [meshFn,if_pos a.le]
      apply (l t).congr'
      filter_upwards [m,(timeLimit g t).abs.eventually (gt_mem_nhds a)] with k r u
      rw [r,meshFn,if_pos u.le]
    · rw [meshFn,if_neg a.not_ge]
      apply tendsto_const_nhds.congr'
      filter_upwards [m,(timeLimit g t).abs.eventually (lt_mem_nhds a)] with k r u
      rw [r,meshFn,if_neg u.not_ge]
  · filter_upwards [h,g.fine.eventually (gt_mem_nhds zero_lt_one)] with m r k
    exact ae_of_all _ (cellDomP g m k.le z r)

theorem quadCap (T : ℝ) (z : 0 ≤ C) {m : ℕ} (u : g.step m ≤ 1) {f : ℝ → ℝ}
    (l : ∀ x, |f x| ≤ C) :
    |quadP g m T f| ≤ ∫ t, boxP T C t := by
  rw [← quadIntegral,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (boxInt T C) (ae_of_all _ (cellDomP g m u z l))

theorem boxNN (T : ℝ) (z : 0 ≤ C) : 0 ≤ ∫ t, boxP T C t := by
  apply integral_nonneg
  intro t
  rw [boxP,Set.indicator_apply]
  split <;> simp [z]

end Marked
end
end


#check Marked.cellShift
#print axioms Marked.cellShift
#check Marked.cellUnique
#print axioms Marked.cellUnique
#check Marked.cellEvent
#print axioms Marked.cellEvent
#check Marked.timeLimit
#print axioms Marked.timeLimit
#check Marked.cellBit
#print axioms Marked.cellBit
#check Marked.cellIntP
#print axioms Marked.cellIntP
#check Marked.cellSumP
#print axioms Marked.cellSumP
#check Marked.quadIntegral
#print axioms Marked.quadIntegral
#check Marked.cellValueP
#print axioms Marked.cellValueP
#check Marked.boxInt
#print axioms Marked.boxInt
#check Marked.cellDomP
#print axioms Marked.cellDomP
#check Marked.awayEnds
#print axioms Marked.awayEnds
#check Marked.quadLimit
#print axioms Marked.quadLimit
#check Marked.quadCap
#print axioms Marked.quadCap
#check Marked.boxNN
#print axioms Marked.boxNN
