import FirstJump.Majorants.Family
import FirstJump.Majorants.Trim
import Mathlib.Probability.ConditionalProbability

/-! # Open sections, conditioning and the simultaneous construction -/

noncomputable section
namespace FirstJump.Majorants
open Set TopologicalSpace MeasureTheory ProbabilityTheory

variable {ι X T D : Type} [TopologicalSpace X] [MetrizableSpace X]
  [TopologicalSpace T] [MetrizableSpace T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T]

abbrev Event (X T : Type) := Set (((X × Cube) × (T × T)) × T)

variable (μ ρ : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

omit [MetrizableSpace X] [MetrizableSpace T] in
/-- Control the integral over the target tape before integrating over m.
This bound is valid for each individual m. -/
theorem section_mass {E : Event X T} (hE : IsOpen E) {c : ℝ}
    (hm : ∀ z m s, μ.real {u | ((z,(m,u)),s) ∈ E} ≤ c) (z : X × Cube) (m : T) :
    (∫ u, sectionProb ρ E (z,(m,u)) ∂μ) ≤ c := by
  let A : Set (T × T) := {p | ((z,(m,p.1)),p.2) ∈ E}
  have ha : MeasurableSet A := (hE.preimage (f := fun p : T × T =>
    ((z,(m,p.1)),p.2)) (by fun_prop)).measurableSet
  let f : T × T → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hi : Integrable f (μ.prod ρ) := (integrable_const _).indicator ha
  have he (u : T) : sectionProb ρ E (z,(m,u)) = ∫ s, f (u,s) ∂ρ := by
    have hs : MeasurableSet {s | (u,s) ∈ A} := measurable_prodMk_left ha
    change ρ.real {s | (u,s) ∈ A} = ∫ s, ({s | (u,s) ∈ A} : Set T).indicator
      (fun _ => (1:ℝ)) s ∂ρ
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [he]
  rw [integral_integral_swap (f := fun u s => f (u,s)) hi]
  refine le_trans (integral_mono hi.integral_prod_right (integrable_const c) ?_) (by simp)
  intro s
  have hs : MeasurableSet {u | (u,s) ∈ A} := measurable_prodMk_right ha
  change (∫ u, ({u | (u,s) ∈ A} : Set T).indicator (fun _ => (1:ℝ)) u ∂μ) ≤ c
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  exact hm z m s

theorem section_prod_mass {E : Event X T} (hE : IsOpen E) {c : ℝ}
    (hm : ∀ z m s, μ.real {u | ((z,(m,u)),s) ∈ E} ≤ c) (z : X × Cube) :
    (∫ w, sectionProb ρ E (z,w) ∂μ.prod μ) ≤ c := by
  have hi : Integrable (fun w => sectionProb ρ E (z,w)) (μ.prod μ) :=
    (sectionApprox ρ hE).limit_integ z
  rw [integral_prod _ hi]
  exact (integral_mono hi.integral_prod_left (integrable_const c)
    (fun m => section_mass μ ρ hE hm z m)).trans (by simp)

variable [CompactSpace X] [CompactSpace T] [TotallyDisconnectedSpace T]

/-- Interface for independently constructed joint open events. -/
theorem major_event [Countable ι] (C : ι → Set T) (hC : ∀ i, μ (C i) ≠ 0)
    (cap : ι → ℝ) (E : ι → Event X T) (ho : ∀ i, IsOpen (E i))
    (hm : ∀ i z m s, μ.real {u | ((z,(m,u)),s) ∈ E i} ≤ cap i) :
    Nonempty (Family (μ.prod μ) cap (fun i => sectionProb (cond μ (C i)) (E i))) := by
  let _ : ∀ i, IsProbabilityMeasure (cond μ (C i)) := fun i => cond_isProbabilityMeasure (hC i)
  exact major _ _ _ (fun i => (sectionApprox _ (ho i)).lsc)
    (fun i => (sectionApprox _ (ho i)).bound)
    (fun i => section_prod_mass μ _ (ho i) (hm i))

abbrev Input (X T : Type) := (X × Cube) × T × T

variable (cyl : D → Set T) (step : ℕ → Input X T → Option D)

def event (c : ℝ) : Event X T :=
  {w | w.1.2.2 ∈ Trim.row μ c cyl step (w.1.1,w.1.2.1,w.2)}

omit [CompactSpace X] [CompactSpace T] [TotallyDisconnectedSpace T] [MetrizableSpace X]
  [MetrizableSpace T] [SecondCountableTopology T] [BorelSpace T] [IsProbabilityMeasure μ] in
theorem event_open (c : ℝ) (ho : ∀ d, IsOpen (cyl d))
    (hw : ∀ n d, IsOpen {y | step n y = some d}) :
    IsOpen (event μ cyl step c) :=
  (Trim.joint_open μ c cyl step ho hw).preimage
    (f := fun w : ((X × Cube) × (T × T)) × T =>
      ((w.1.1,w.1.2.1,w.2),w.1.2.2)) (by fun_prop)

omit [CompactSpace X] [CompactSpace T] [TotallyDisconnectedSpace T] [MetrizableSpace X]
  [MetrizableSpace T] [SecondCountableTopology T] [BorelSpace T] [TopologicalSpace T]
  [TopologicalSpace X] in
theorem event_eq {z : X × Cube} {m s : T} {c : ℝ}
    (hr : ∀ k, ∃ d, step k (z,m,s) = some d)
    (hm : μ.real (Trim.raw cyl step (z,m,s)) ≤ c) :
    {u | ((z,(m,u)),s) ∈ event μ cyl step c} = Trim.raw cyl step (z,m,s) :=
  Trim.row_eq_raw μ c cyl step hr hm

omit [CompactSpace X] [CompactSpace T] [TotallyDisconnectedSpace T] in
theorem event_bounds {c : ℝ} (hc : 0 ≤ c) (ho : ∀ d, IsOpen (cyl d))
    (hw : ∀ n d, IsOpen {y | step n y = some d}) :
    LowerSemicontinuous (sectionProb ρ (event μ cyl step c)) ∧
    (∀ a, sectionProb ρ (event μ cyl step c) a ∈ Icc 0 1) ∧
    ∀ z m, (∫ u, sectionProb ρ (event μ cyl step c) (z,(m,u)) ∂μ) ≤ c := by
  have h := event_open μ cyl step c ho hw
  exact ⟨(sectionApprox ρ h).lsc, (sectionApprox ρ h).bound,
    section_mass μ ρ h (fun z m s => Trim.row_cap μ c cyl step hc (z,m,s))⟩

/-- All rows use the same cube. The only evidence required from the shifted
simulation is openness of each successful finite step output. -/
theorem major_trimmed [Countable ι] (C : ι → Set T) (hC : ∀ i, μ (C i) ≠ 0)
    (level : ι → ℕ) (ho : ∀ d, IsOpen (cyl d))
    (run : ι → ℕ → Input X T → Option D)
    (hw : ∀ i n d, IsOpen {y | run i n y = some d}) :
    Nonempty (Family (μ.prod μ) (fun i => (2:ℝ)⁻¹ ^ level i)
      (fun i => sectionProb (cond μ (C i)) (event μ cyl (run i) ((2:ℝ)⁻¹ ^ level i)))) :=
  major_event μ C hC _ _ (fun i => event_open μ cyl (run i) _ ho (hw i))
    (fun i z m s => Trim.row_cap μ ((2:ℝ)⁻¹ ^ level i) cyl (run i) (by positivity) (z,m,s))

end FirstJump.Majorants

