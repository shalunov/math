module
public import SKRFiber
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained}

def empiricalFiber (ρ : ProbabilityMeasure CloneRetained) (l : Fin m → Fin d) (A : PinPanel d) :
    Set ↥Band :=
  {v | (A,v) ∈ (ρ.toMeasure.map (fun x => (panelRead (initialPins d) x.1,
    (x.2 (cloneGlobalMomentKey (initialPins d) l)).2))).support}

theorem empirical_point (h : retainedAlong hg hb N i ρ) (r : Fin d ↪ ℕ)
    (l : Fin m → Fin d) (s : x ∈ ρ.toMeasure.support) :
    (x.2 (cloneGlobalMomentKey r l)).2 ∈ empiricalFiber ρ l (panelRead r x.1) := by
  let p : MarkedPanel d → PinPanel d × ↥Band := fun z => (z.1,z.2.2)
  have c : Continuous p := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  change p (markedRead r l x) ∈ (ρ.toMeasure.map (p ∘ markedRead (initialPins d) l)).support
  rw [← Measure.map_map c.measurable (marked_continuous _ _).measurable,Measure.mem_support_iff_forall]
  intro U hu
  obtain ⟨V,v,w,a⟩ := mem_nhds_iff.mp hu
  apply lt_of_lt_of_le _ (measure_mono v)
  rw [Measure.map_apply c.measurable w.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp (support_panel h r l s) _
    (c.continuousAt (w.mem_nhds a))

theorem fiber_bracket (h : retainedAlong hg hb N i ρ) (f : onFiber ρ x)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) :
    ∃ a b : ↥Band, a ∈ empiricalFiber ρ l (panelRead r x.1) ∧
      b ∈ empiricalFiber ρ l (panelRead r x.1) ∧
      restoredMean ρ x (cloneGlobalMomentKey r l) ∈ Set.Icc a.val b.val := by
  let k := cloneGlobalMomentKey r l
  have s : Integrable (fun u : TestTable => (u k).2.val) (tableLaw ρ x.1) :=
    (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun u =>
      (Real.norm_eq_abs _).trans_le (abs_le.mpr (u k).2.property))
  obtain ⟨a,ha,e⟩ := exists_notMem_null_le_integral s (ae_iff.mp f.1)
  obtain ⟨b,hb',g⟩ := exists_notMem_null_integral_le s (ae_iff.mp f.1)
  rw [f.2]
  exact ⟨(a k).2,(b k).2,empirical_point h r l (x:=(x.1,a)) (not_not.mp ha),
    empirical_point h r l (x:=(x.1,b)) (not_not.mp hb'),e,g⟩

theorem fiber_closed {l : Fin m → Fin d} {A : ℕ → PinPanel d} {v : ℕ → ↥Band}
    {B : PinPanel d} {b : ↥Band} (s : ∀ n, v n ∈ empiricalFiber ρ l (A n))
    (a : Tendsto A atTop (𝓝 B)) (e : Tendsto v atTop (𝓝 b)) :
    b ∈ empiricalFiber ρ l B :=
  Measure.isClosed_support.mem_of_tendsto (a.prodMk_nhds e) (.of_forall s)

-- REPORTS
end SK
end
end
#check SK.empirical_point
#print axioms SK.empirical_point
#check SK.fiber_bracket
#print axioms SK.fiber_bracket
#check SK.fiber_closed
#print axioms SK.fiber_closed
