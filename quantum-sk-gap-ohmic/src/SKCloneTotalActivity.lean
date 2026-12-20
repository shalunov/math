module
public import SKCloneOriginalConditionalEvent
public import SKOriginalPinTail
public import SKCloneActualMixedPinTail
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {n : ℕ} {Γ β : ℝ}

theorem clone_full_clock_flips {a β u : ℝ} (hau : a≤u) {k : ℕ} (w : Tape n k)
    (hw : valid β u k w) : flips (Ioc a β) k w=k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    have h : u<w.2.1 ∧ w.2.1<β ∧ valid β w.2.1 k w.2.2 := hw
    simp only [flips]
    rw [if_pos (show w.2.1∈Ioc a β from ⟨hau.trans_lt h.1,h.2.1.le⟩),
      ih (hau.trans h.1.le) w.2.2 h.2.2,add_comm]

theorem clone_marked_valid_ae (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) (g : Sample n) :
    ∀ᵐ p ∂clonePanelMarked Γ β a K g, valid β 0 p.count p.tape := by
  rw [ae_iff]
  have h0 := ae_iff.mp (original_valid_tapes_ae (energy g) Γ β)
  have h := clone_panel_marked_domination hΓ hβ a K g
    {p | ¬ valid β 0 p.count p.tape}
  exact nonpos_iff_eq_zero.mp (h.trans_eq (by rw [Measure.smul_apply,smul_eq_mul,h0,mul_zero]))

def cloneCountBad (n : ℕ) (B : ℝ) : Set (History n) := {p | n*B < (p.count:ℝ)}

theorem clone_count_bad_meas (n : ℕ) (B : ℝ) : MeasurableSet (cloneCountBad n B) :=
  measurableSet_lt measurable_const ((measurable_of_countable (fun j : ℕ=>(j:ℝ))).comp count_meas)

def cloneMarkJumpCost (Γ β a : ℝ) (K : Kern) : ℝ :=
  2*(‖K‖+|a|)+Γ*β*(Real.exp 2-1)

/-- Original period-count tail, in the physically normalized mark,
    uniform in the actual disorder. This also works at zero mark. -/
theorem clone_marked_count_tail (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) (g : Sample n) (B : ℝ) :
    (clonePanelMarked Γ β a K g).real (cloneCountBad n B) ≤
      Real.exp (1-(n:ℝ)*(B-cloneMarkJumpCost Γ β a K)) := by
  let μ := clonePanelMarked Γ β a K g
  have he : cloneCountBad n B =ᵐ[μ] {p | (n:ℝ)*B<(Jumps (Ioc 0 β) p:ℝ)} := by
    filter_upwards [clone_marked_valid_ae hΓ hβ a K g] with p hp
    apply propext
    change ((n:ℝ)*B < (p.count:ℝ)) ↔ (n:ℝ)*B < (Jumps (Ioc 0 β) p:ℝ)
    rw [Jumps,clone_full_clock_flips (a:=0) le_rfl p.tape hp]
  unfold Measure.real
  rw [measure_congr he]
  change μ.real {p | (n:ℝ)*B<(Jumps (Ioc 0 β) p:ℝ)} ≤ _
  have hArc := clone_panel_direct_clock_arc (a:=0) (b:=β) le_rfl hβ.le le_rfl
  refine (original_pin_window_tail_under_domination (energy g) hΓ hβ hArc
    (u:=1) (B:=(n:ℝ)*B) (by norm_num) (clone_panel_marked_domination hΓ hβ a K g)).trans_eq ?_
  unfold cloneMarkJumpCost
  congr 1
  simp only [sub_zero,one_mul]
  ring

/-- The true same-disorder countably infinite normalized original
    replicas, not finite projections pasted into an array. -/
def cloneOriginalInfinite (Γ β a : ℝ) (K : Kern) (g : Sample n) : Measure (ℕ→History n) :=
  Measure.infinitePi (fun _ : ℕ=>clonePanelMarked Γ β a K g)

theorem clone_original_infinite_meas (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) :
    Measurable (cloneOriginalInfinite (n:=n) Γ β a K) := by
  have hI (g : Sample n) (i : ℕ) : IsProbabilityMeasure
      ((fun _ : ℕ=>clonePanelMarked Γ β a K g) i) :=
    clone_panel_marked_probability hΓ hβ a K g
  have (g : Sample n) : IsProbabilityMeasure (cloneOriginalInfinite Γ β a K g) := by
    unfold cloneOriginalInfinite
    infer_instance
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro E hE
  obtain ⟨s,S,hS,rfl⟩ := (mem_measurableCylinders E).mp hE
  have he (g : Sample n) : cloneOriginalInfinite Γ β a K g (cylinder s S) =
      (Measure.pi (fun _ : s=>clonePanelMarked Γ β a K g)) S := by
    have hmap := @Measure.infinitePi_map_restrict ℕ (fun _=>History n) _
      (fun _=>clonePanelMarked Γ β a K g) (hI g) s
    rw [cylinder,← Measure.map_apply (Finset.measurable_restrict s) hS,cloneOriginalInfinite,hmap]
  simp_rw [he]
  exact (Measure.measurable_coe hS).comp (clone_site_actual_product_measure_meas hΓ hβ a K)

def cloneOriginalInfiniteKernel (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) :
    Kernel (Sample n) (ℕ→History n) :=
  ⟨cloneOriginalInfinite Γ β a K,clone_original_infinite_meas hΓ hβ a K⟩

instance cloneOriginalInfiniteKernel_markov (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) :
    IsMarkovKernel (cloneOriginalInfiniteKernel (n:=n) hΓ hβ a K) := by
  constructor
  intro g
  have hI (i : ℕ) : IsProbabilityMeasure ((fun _ : ℕ=>clonePanelMarked Γ β a K g) i) :=
    clone_panel_marked_probability hΓ hβ a K g
  change IsProbabilityMeasure (Measure.infinitePi _)
  infer_instance

end SK
end
end
#print axioms SK.clone_marked_count_tail
#print axioms SK.clone_original_infinite_meas
#print axioms SK.cloneOriginalInfiniteKernel_markov
