module
public import SKTensorArc

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

abbrev Rail (n : ℕ) := ℝ → Cube n
def atUnit (β t : ℝ) := β * max 0 (min t 1)
def rail (β : ℝ) (p : History n) : Rail n := fun t => spinPath p (atUnit β t)
def stitch (β : ℝ) (z : History m × History n) : Rail (m+n) :=
  fun t => tensorSite m n (rail β z.1 t, rail β z.2 t)

theorem rail_m (β : ℝ) : Measurable (rail (n:=n) β) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp spin_meas

theorem stitch_m (β : ℝ) : Measurable (stitch (m:=m) (n:=n) β) :=
  measurable_pi_lambda _ fun t => (measurable_of_countable (tensorSite m n)).comp
    ((((measurable_pi_apply (t:ℝ)).comp (rail_m (n:=m) β)).comp measurable_fst).prodMk
      (((measurable_pi_apply (t:ℝ)).comp (rail_m (n:=n) β)).comp measurable_snd))

def pins (β : ℝ) (x : Rail n) (l : List ℝ) : Plan n :=
  l.map (fun t => (atUnit β t,fun y => if y = x t then 1 else 0))

theorem atUnit_mono (hb : 0 ≤ β) : Monotone (atUnit β) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min h le_rfl)) hb

theorem pins_order (hb : 0 ≤ β) (x : Rail n) (l : List ℝ) (hl : l.Pairwise (· ≤ ·))
    (v : ℝ) (hv : v ≤ β) (h : ∀ t ∈ l, v ≤ atUnit β t) : ordered β v (pins β x l) := by
  induction l generalizing v with
  | nil => exact hv
  | cons t l ih =>
    rw [List.pairwise_cons] at hl
    exact ⟨h t (by simp),ih hl.2 _ (mul_le_of_le_one_right hb
      (max_le zero_le_one (min_le_right _ _))) (fun r hr => atUnit_mono hb (hl.1 r hr))⟩

theorem pins_obs (β : ℝ) (x : Rail n) (p : History n) (l : List ℝ) :
    observe (spinPath p) (pins β x l) =
      if ∀ t ∈ l, rail β p t = x t then 1 else 0 := by
  induction l with
  | nil => simp [observe,pins]
  | cons t l ih =>
    rw [show pins β x (t :: l) = (atUnit β t,fun y => if y = x t then 1 else 0) :: pins β x l from rfl]
    simp only [observe,ih,List.forall_mem_cons,rail]
    by_cases e : spinPath p (atUnit β t) = x t <;> simp [e]
    exact if_congr Iff.rfl rfl rfl

def pinEvent (β : ℝ) (x : Rail n) (S : Finset ℝ) : Set (History n) :=
  {p | ∀ t ∈ S, rail β p t = x t}

theorem pins_trace (hg : 0 ≤ Γ) (hb : 0 < β) (x : Rail n) (S : Finset ℝ) :
    ((freeLoops n Γ β).real (pinEvent β x S) : ℂ) =
    Matrix.trace (markedM 0 Γ β 0 (pins β x (S.sort (· ≤ ·)))) /
      ↑((2 * Real.cosh (β*Γ))^n) := by
  have mm : MeasurableSet (pinEvent β x S) := by
    have e : pinEvent β x S = ⋂ t : S, {p | rail β p t = x t} := by ext; simp [pinEvent]
    rw [e]
    exact MeasurableSet.iInter fun t =>
      ((measurable_pi_apply (t:ℝ)).comp (rail_m (n:=n) β)) (measurableSet_singleton (x t))
  have h := ordered_trace 0 hg hb.le (pins_order hb.le x _ (S.pairwise_sort (· ≤ ·)) 0
    hb.le fun t _ => mul_nonneg hb.le (le_max_left _ _))
  rw [free_partition] at h
  rw [← h,show (fun p => observe (spinPath p) (pins β x (S.sort (· ≤ ·)))) =
    (pinEvent β x S).indicator (fun _ => (1 : ℂ)) by
      ext p : 1
      by_cases h' : p ∈ pinEvent β x S
      · rw [Set.indicator_of_mem h',pins_obs,if_pos (by simpa [pinEvent] using h')]
      · rw [Set.indicator_of_notMem h',pins_obs,if_neg (by simpa [pinEvent] using h')],integral_indicator mm,setIntegral_const]
  simp [freeLoops,Complex.real_smul]

theorem pins_split (β Γ v : ℝ) (x : Rail (m+n)) (l : List ℝ) :
    Factors (markedM 0 Γ β v (pins β x l))
      (markedM 0 Γ β v (pins β (fun t => ((tensorSite m n).symm (x t)).1) l))
      (markedM 0 Γ β v (pins β (fun t => ((tensorSite m n).symm (x t)).2) l)) := by
  induction l generalizing v with
  | nil => exact factors_arc _ _ _ _ _
  | cons t l ih =>
    simp only [pins,List.map_cons,markedM]
    apply factors_mul (factors_arc _ _ _ _ _)
    refine factors_mul (factors_diag ?_) (ih _)
    rintro ⟨a,b⟩
    simp only [← Equiv.eq_symm_apply,Prod.ext_iff]
    by_cases e : a = ((tensorSite m n).symm (x t)).1 <;> simp [e]

-- REPORTS
end SK
end
end
#check SK.rail_m
#print axioms SK.rail_m
#check SK.stitch_m
#print axioms SK.stitch_m
#check SK.atUnit_mono
#print axioms SK.atUnit_mono
#check SK.pins_order
#print axioms SK.pins_order
#check SK.pins_obs
#print axioms SK.pins_obs
#check SK.pins_trace
#print axioms SK.pins_trace
#check SK.pins_split
#print axioms SK.pins_split
