module
public import SKRHits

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
set_option maxHeartbeats 160000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def panelEmpirical (l : Fin m → Fin d) (x : CloneRetained) : PinPanel d × ↥Band :=
  (panelRead (initialPins d) x.1,(x.2 (cloneGlobalMomentKey (initialPins d) l)).2)

def physicalEmpirical (β : ℝ) (l : Fin m → Fin d) (hn : 0 < n) (p : Fin d → History n) :
    PinPanel d × ↥Band :=
  (clone_original_full_overlap_panel β p, ⟨clone_original_actual_empirical_moment β l p,
    abs_le.mp (clone_empirical_moment_cap hn β l p)⟩)

theorem panel_empirical_cont (l : Fin m → Fin d) : Continuous (panelEmpirical l) :=
  ((panel_continuous _).comp continuous_fst).prodMk
    (continuous_snd.comp ((continuous_apply _).comp continuous_snd))

theorem physical_empirical_meas (β : ℝ) (l : Fin m → Fin d) (hn : 0 < n) :
    Measurable (physicalEmpirical β l hn) :=
  by
  have a : Measurable (clone_original_full_overlap_panel (R:=Fin d) (n:=n) β) :=
    measurable_pi_lambda _ fun j => clone_panel_full_meas β j.1 j.2
  exact a.prodMk (clone_empirical_moment_meas (n:=n) β l).subtype_mk

def panelMass (Γ β : ℝ) (l : Fin m → Fin d) (hn : 0 < n) (U : Set (PinPanel d × ↥Band)) :=
  ∫⁻ g : Sample n, Measure.pi (fun _ : Fin d => gibbsLoops (energy g) Γ β)
      (physicalEmpirical β l hn ⁻¹' U) ∂disorder n

theorem panel_mass_exact (hg : 0 ≤ Γ) (hb : 0 < β) (a : Fin n) (l : Fin m → Fin d)
    {U : Set (PinPanel d × ↥Band)} (o : MeasurableSet U) :
    (cloneRetainedLaw hg hb 0 0 a).toMeasure (panelEmpirical l ⁻¹' U) =
      panelMass Γ β l (Fin.pos a) U := by
  let κ := cloneOriginalInfiniteKernel (n:=n) hg hb 0 0
  let r := initialPins d
  have v := (panel_empirical_cont l).measurable o
  have w := physical_empirical_meas β l (Fin.pos a) o
  have t : Measurable (fun p : ℕ → History n => fun j => p (r j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (r j))
  change ((κ ∘ₘ disorder n).map (cloneRetainedActual β a)) (panelEmpirical l ⁻¹' U) = _
  rw [Measure.map_apply (clone_retained_actual_meas β a) v,Measure.bind_apply
    ((clone_retained_actual_meas β a) v) κ.aemeasurable]
  apply lintegral_congr
  intro g
  change cloneOriginalInfinite Γ β 0 0 g
    ((fun p : ℕ → History n => fun j => p (r j)) ⁻¹' (physicalEmpirical β l (Fin.pos a) ⁻¹' U)) = _
  rw [← Measure.map_apply t w,clone_actual_finite_replica_map hg hb 0 0 r g,
    clone_marked_zero_exact hg hb g]

theorem fiber_persists (h : retainedAlong hg hb N i ρ)
    {l : Fin m → Fin d} {B : PinPanel d} {v : ↥Band} (s : v ∈ empiricalFiber ρ l B)
    {U : Set (PinPanel d × ↥Band)} (o : IsOpen U) (a : (B,v) ∈ U) :
    0 < liminf (fun k => panelMass Γ β l (Fin.pos (i k)) U) atTop := by
  have z : (B,v) ∈ (ρ.toMeasure.map (panelEmpirical l)).support := s
  have e := (Measure.mem_support_iff_forall _).mp z U (o.mem_nhds a)
  rw [Measure.map_apply (panel_empirical_cont l).measurable o.measurableSet] at e
  have f := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.2 (o.preimage (panel_empirical_cont l))
  simpa only [panel_mass_exact hg hb _ l o.measurableSet] using e.trans_le f

theorem fiber_closed_rule (h : retainedAlong hg hb N i ρ)
    {l : Fin m → Fin d} {B : PinPanel d} {v : ↥Band} (s : v ∈ empiricalFiber ρ l B)
    {U : Set (PinPanel d × ↥Band)} (o : IsClosed U)
    (a : ∀ k (p : Fin d → History (N k)), physicalEmpirical β l (Fin.pos (i k)) p ∈ U) :
    (B,v) ∈ U := by
  by_contra u
  have e := fiber_persists h s o.isOpen_compl u
  have w (k) : panelMass Γ β l (Fin.pos (i k)) Uᶜ = 0 := by
    have g : physicalEmpirical β l (Fin.pos (i k)) ⁻¹' Uᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => hp (a k p)
    simp [panelMass,g]
  simp only [w,liminf_const,lt_self_iff_false] at e

-- REPORTS
end SK
end
end
#check SK.panel_empirical_cont
#print axioms SK.panel_empirical_cont
#check SK.physical_empirical_meas
#print axioms SK.physical_empirical_meas
#check SK.panel_mass_exact
#print axioms SK.panel_mass_exact
#check SK.fiber_persists
#print axioms SK.fiber_persists
#check SK.fiber_closed_rule
#print axioms SK.fiber_closed_rule
