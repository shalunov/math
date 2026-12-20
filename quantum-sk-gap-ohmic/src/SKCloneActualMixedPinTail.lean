module
public import SKCloneActualMixedPins
public import SKClonePanelHilbertWindows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ} {R ι : Type*} [Fintype R] [Fintype ι]

theorem clone_panel_eval_set {μ : Measure (History n)} [IsProbabilityMeasure μ]
    (j : R) {E : Set (History n)} (hE : MeasurableSet E) :
    (Measure.pi (fun _ : R=>μ)).real ((fun p : R→History n=>p j) ⁻¹' E) = μ.real E := by
  have h := (measurePreserving_eval (fun _ : R=>μ) j).map_eq
  unfold Measure.real
  rw [← Measure.map_apply (measurable_pi_apply j) hE,h]

/-- Exact physical clock windows, including one-sided windows at
    the endpoints, are ordinary arcs for the original jump estimate. -/
theorem clone_panel_direct_clock_arc {a b β : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤β) :
    PhysicalArc β (Ioc a b) (b-a) :=
  direct_arc ha hab hb measurableSet_Ioc Ioo_subset_Ioc_self Ioc_subset_Icc_self

/-- The probability of the full joint bad-window event is bounded
    by the same two physical jumps for every panel entry. This starts
    with the exact normalized marked product of the original path
    law, and does not postulate the window marginals. -/
theorem clone_panel_bad_tail {Γ β a ε u : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (hu : 0≤u)
    (K : Kern) (g : Sample n) (E : ι→ClonePinEntry R)
    (ha : ∀ i,0≤(E i).a ∧ (E i).a≤(E i).b ∧ (E i).b≤β)
    (hc : ∀ i,0≤(E i).c ∧ (E i).c≤(E i).e ∧ (E i).e≤β) :
    let μ := Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)
    μ.real (clonePanelBad E (n*ε)) ≤ ∑ i,
      (Real.exp (1-u*(n*ε)+n*(2*(‖K‖+|a|)+Γ*((E i).b-(E i).a)*(Real.exp (u+1)-1))) +
        Real.exp (1-u*(n*ε)+n*(2*(‖K‖+|a|)+Γ*((E i).e-(E i).c)*(Real.exp (u+1)-1)))) := by
  intro μ
  let ν := clonePanelMarked Γ β a K g
  have : IsProbabilityMeasure ν := clone_panel_marked_probability hΓ hβ a K g
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let A (i : ι) : Set (History n) := {p | n*ε<(Jumps (Ioc (E i).a (E i).b) p:ℝ)}
  let B (i : ι) : Set (History n) := {p | n*ε<(Jumps (Ioc (E i).c (E i).e) p:ℝ)}
  have hA (i : ι) : MeasurableSet (A i) :=
    measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ=>(k:ℝ))).comp (jumps_meas measurableSet_Ioc))
  have hB (i : ι) : MeasurableSet (B i) :=
    measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ=>(k:ℝ))).comp (jumps_meas measurableSet_Ioc))
  let Bad (i : ι) : Set (R→History n) :=
    ((fun p=>p (E i).r₁) ⁻¹' A i) ∪ ((fun p=>p (E i).r₂) ⁻¹' B i)
  have haev : μ.real (⋃ i,Bad i) ≤ ∑ i,μ.real (Bad i) := by
    unfold Measure.real
    rw [← ENNReal.toReal_sum (fun i _=>measure_ne_top μ (Bad i))]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _=>measure_ne_top μ (Bad i)))
      (measure_iUnion_fintype_le μ Bad)
  change μ.real (⋃ i,Bad i)≤_
  refine haev.trans (Finset.sum_le_sum (fun i _=>?_))
  unfold Bad
  refine (measureReal_union_le _ _).trans ?_
  change (Measure.pi (fun _ : R=>ν)).real ((fun p=>p (E i).r₁) ⁻¹' A i)+
    (Measure.pi (fun _ : R=>ν)).real ((fun p=>p (E i).r₂) ⁻¹' B i)≤_
  rw [clone_panel_eval_set (E i).r₁ (hA i),clone_panel_eval_set (E i).r₂ (hB i)]
  have hd := clone_panel_marked_domination hΓ hβ a K g
  exact add_le_add
    (original_pin_window_tail_under_domination (energy g) hΓ hβ
      (clone_panel_direct_clock_arc (ha i).1 (ha i).2.1 (ha i).2.2) hu hd)
    (original_pin_window_tail_under_domination (energy g) hΓ hβ
      (clone_panel_direct_clock_arc (hc i).1 (hc i).2.1 (hc i).2.2) hu hd)

/-- Uniform in the genuine disorder sample: at fixed pin panel
    and fixed polynomial, sufficiently narrow declared windows
    let the exact marked joint moments be replaced by smearing
    with an adjustable exponential-in-volume error. -/
theorem clone_actual_mixed_pins_exponential {Γ β a ε u η : ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n) (hε : 0≤ε) (hu : 0≤u)
    (K : Kern) (g : Sample n) (E : ι→ClonePinEntry R) (k : ι→ℕ)
    (ha : ∀ i,0≤(E i).a ∧ (E i).a≤(E i).b ∧ (E i).b≤β)
    (hc : ∀ i,0≤(E i).c ∧ (E i).c≤(E i).e ∧ (E i).e≤β)
    (hL : ∀ i,2*(‖K‖+|a|)+Γ*((E i).b-(E i).a)*(Real.exp (u+1)-1)+η≤u*ε)
    (hR : ∀ i,2*(‖K‖+|a|)+Γ*((E i).e-(E i).c)*(Real.exp (u+1)-1)+η≤u*ε) :
    let μ := Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)
    |(∫ p,∏ i,clonePanelRaw (E i) p ^ k i ∂μ) -
      (∫ p,∏ i,clonePanelSmooth (E i) p ^ k i ∂μ)| ≤
      4*ε*(∑ i,(k i:ℝ))+4*(Fintype.card ι:ℝ)*Real.exp (1-n*η) := by
  intro μ
  have h := clone_actual_mixed_pins_event_bound (a:=a) hΓ hβ hn hε K g E k
  have ht := clone_panel_bad_tail (a:=a) (ε:=ε) hΓ hβ hu K g E ha hc
  have hm : μ.real (clonePanelBad E (n*ε)) ≤
      ∑ _ : ι, (Real.exp (1-n*η)+Real.exp (1-n*η)) := by
    refine ht.trans (Finset.sum_le_sum (fun i _=>?_))
    refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
    · nlinarith only [mul_le_mul_of_nonneg_left (hL i) (Nat.cast_nonneg n : (0:ℝ)≤n)]
    · nlinarith only [mul_le_mul_of_nonneg_left (hR i) (Nat.cast_nonneg n : (0:ℝ)≤n)]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hm
  have hm' : 2*μ.real (clonePanelBad E (n*ε))≤4*(Fintype.card ι:ℝ)*Real.exp (1-n*η) := by
    nlinarith only [hm]
  exact h.trans (add_le_add_right hm' (4*ε*(∑ i,(k i:ℝ))))

end SK
end
end
#print axioms SK.clone_panel_bad_tail
#print axioms SK.clone_actual_mixed_pins_exponential
