module
public import SKCompactLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

variable {β : ℝ} {c : ℝ → ℝ}

theorem testK_bound {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (x : CompactX) :
    ‖testK t x‖ ≤ 2 := by
  have p := x.property.1
  rw [testK,ratioK,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  linarith [Real.rpow_le_one p x.property.2 ht.1,
    Real.rpow_le_one p x.property.2 (sub_nonneg.mpr ht.2)]

def escaped (x : CompactX) : ℝ := if x.val = 0 then 1 else 0

theorem no_escape (h : Foldable β c) {ρ : ProbabilityMeasure CompactX}
    (e : ∀ t ∈ Set.Ioo (0:ℝ) 1, (∫ x, testK t x ∂(ρ : Measure CompactX)) = c (β*t)) :
    ∀ᵐ x ∂(ρ : Measure CompactX), 0 < x.val := by
  let t := fun n : ℕ => 1/((n:ℝ)+2)
  have l : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun i : ℕ =>
      show (i:ℝ) ≤ i+2 by linarith) tendsto_natCast_atTop_atTop)
  have q (n : ℕ) : t n ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by unfold t;positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have b (n : ℕ) := Set.Ioo_subset_Icc_self (q n)
  have g (x : CompactX) :
      Tendsto (fun n => 1-testK (t n) x) atTop (𝓝 (escaped x)) := by
    by_cases p : x.val = 0
    · simp only [testK,ratioK,p,Real.zero_rpow (q _).1.ne',
        Real.zero_rpow (sub_pos.mpr (q _).2).ne',escaped,if_true,add_zero,zero_div,sub_zero]
      exact tendsto_const_nhds
    have a : ContinuousAt (fun u => 1-testK u x) 0 := by
      unfold testK ratioK
      fun_prop (disch := first | exact Or.inl p | have := x.property.1;positivity)
    simpa [Function.comp_def,testK,ratioK,escaped,p,div_self (by
      have := x.property.1;positivity : 1+x.val ≠ 0)] using a.tendsto.comp l
  have r := tendsto_integral_of_dominated_convergence (μ := (ρ : Measure CompactX))
    (F := fun n x => 1-testK (t n) x) (f := escaped) (fun _ => (3:ℝ))
    (fun n => (continuous_const.sub (testK_cont (b n))).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => by
      linarith [norm_sub_le (1:ℝ) (testK (t n) x),norm_one (α := ℝ),testK_bound (b n) x])
    (Eventually.of_forall g)
  have a : Tendsto (fun n => 1-c (β*t n)) atTop (𝓝 0) := by
    simpa [h.start,Function.comp_def] using (h.cont.continuousAt.tendsto.comp
      (l.const_mul β)).const_sub 1
  have w : (∫ x, escaped x ∂(ρ : Measure CompactX)) = 0 := by
    refine tendsto_nhds_unique r (a.congr fun n => ?_)
    rw [integral_sub (integrable_const _) ((testK_cont (b n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), e _ (q n)]
    simp
  have im : Measurable escaped :=
    Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
      measurable_const measurable_const
  have ie : Integrable escaped (ρ : Measure CompactX) :=
    (integrable_const (1:ℝ)).mono' im.aestronglyMeasurable
      (Eventually.of_forall fun x => by unfold escaped;split <;> simp)
  have p := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (p := fun x => 0 ≤ escaped x) fun x => by
      unfold escaped;split <;> simp) ie).mp w
  filter_upwards [p] with x hx
  exact lt_of_le_of_ne x.property.1 fun k => by simp [escaped,k.symm] at hx

-- REPORTS
end SK
end
end
#check SK.testK_bound
#print axioms SK.testK_bound
#check SK.no_escape
#print axioms SK.no_escape
