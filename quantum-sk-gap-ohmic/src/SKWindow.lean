module
public import SKWhiteNoise

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {ι : Type} [Fintype ι]

def Tame (f : P → ℝ) := Measurable f ∧ ∃ C : ℝ, ∀ p, |f p| ≤ C

def LocalCap (F : ℝ → P → ℝ) :=
  ∀ t, Measurable (F t) ∧ ∃ C : ℝ, ∀ᶠ u in 𝓝 t, ∀ p, |F u p| ≤ C

variable {f g : P → ℝ} {A B : ℝ → P → ℝ}

theorem fixed_window (h : Tame f) : LocalCap (fun _ => f) := by
  obtain ⟨m,C,r⟩ := h
  exact fun _ => ⟨m,C,Eventually.of_forall fun _ => r⟩

theorem scalar_window {a : ℝ → ℝ} (h : Continuous a) :
    LocalCap (fun t (_ : P) => a t) := by
  intro t
  exact ⟨measurable_const,|a t| + 1, (h.abs.continuousAt.eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ ht _ => le_of_lt ht⟩

theorem local_tame (h : LocalCap A) (t : ℝ) : Tame (A t) := by
  obtain ⟨m,C,r⟩ := h t
  exact ⟨m,C,r.self_of_nhds⟩

theorem window_add (a : LocalCap A) (b : LocalCap B) :
    LocalCap (fun t p => A t p + B t p) := by
  intro t
  obtain ⟨m,C,r⟩ := a t
  obtain ⟨n,D,s⟩ := b t
  exact ⟨m.add n,C+D,(r.and s).mono fun _ h p =>
    (abs_add_le ..).trans (add_le_add (h.1 p) (h.2 p))⟩

theorem window_mul (a : LocalCap A) (b : LocalCap B) :
    LocalCap (fun t p => A t p * B t p) := by
  intro t
  obtain ⟨m,C,r⟩ := a t
  obtain ⟨n,D,s⟩ := b t
  refine ⟨m.mul n,C*D,(r.and s).mono fun _ h p => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h.1 p) (h.2 p) (abs_nonneg _) ((abs_nonneg _).trans (h.1 p))

theorem window_sum {F : ι → ℝ → P → ℝ} (h : ∀ i, LocalCap (F i)) :
    LocalCap (fun t p => ∑ i, F i t p) := by
  intro t
  choose C r using fun i => (h i t).2
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (h i t).1),∑ i, C i,?_⟩
  filter_upwards [eventually_all.mpr r] with u hu p
  exact (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => hu i p)

theorem window_exp (a : LocalCap A) : LocalCap (fun t p => Real.exp (A t p)) := by
  intro t
  obtain ⟨m,C,r⟩ := a t
  refine ⟨m.exp,Real.exp C,r.mono fun _ h p => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (h p))

theorem tame_const (c : ℝ) : Tame (fun _ : P => c) := ⟨measurable_const,|c|,fun _ => le_rfl⟩
theorem tame_mul (a : Tame f) (b : Tame g) : Tame (fun p => f p * g p) :=
  local_tame (window_mul (fixed_window a) (fixed_window b)) 0
theorem tame_add (a : Tame f) (b : Tame g) : Tame (fun p => f p + g p) :=
  local_tame (window_add (fixed_window a) (fixed_window b)) 0
theorem tame_exp (a : Tame f) : Tame (fun p => Real.exp (f p)) :=
  local_tame (window_exp (fixed_window a)) 0
theorem tame_sum {F : ι → P → ℝ} (h : ∀ i, Tame (F i)) :
    Tame (fun p => ∑ i, F i p) :=
  local_tame (window_sum (F := fun i _ => F i) fun i => fixed_window (h i)) 0

variable {μ : Measure P} [IsProbabilityMeasure μ]

theorem tame_int (h : Tame f) : Integrable f μ := by
  obtain ⟨m,C,r⟩ := h
  exact Integrable.of_bound m.aestronglyMeasurable C (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs];exact r p)

theorem window_diff (a : LocalCap A) (b : LocalCap B)
    (d : ∀ t p, HasDerivAt (fun u => A u p) (B t p) t) (t : ℝ) :
    HasDerivAt (fun u => ∫ p, A u p ∂μ) (∫ p, B t p ∂μ) t := by
  obtain ⟨C,r⟩ := (b t).2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=A) (F':=B) r
    (Eventually.of_forall fun u => (a u).1.aestronglyMeasurable)
    (tame_int (local_tame a t)) (b t).1.aestronglyMeasurable
    (Eventually.of_forall fun p u hu => by rw [Real.norm_eq_abs];exact hu p)
    (integrable_const C) (Eventually.of_forall fun p u _ => d u p)).2

-- REPORTS
end SK
end
end
#check SK.fixed_window
#print axioms SK.fixed_window
#check SK.scalar_window
#print axioms SK.scalar_window
#check SK.local_tame
#print axioms SK.local_tame
#check SK.window_add
#print axioms SK.window_add
#check SK.window_mul
#print axioms SK.window_mul
#check SK.window_sum
#print axioms SK.window_sum
#check SK.window_exp
#print axioms SK.window_exp
#check SK.tame_const
#print axioms SK.tame_const
#check SK.tame_mul
#print axioms SK.tame_mul
#check SK.tame_add
#print axioms SK.tame_add
#check SK.tame_exp
#print axioms SK.tame_exp
#check SK.tame_sum
#print axioms SK.tame_sum
#check SK.tame_int
#print axioms SK.tame_int
#check SK.window_diff
#print axioms SK.window_diff
