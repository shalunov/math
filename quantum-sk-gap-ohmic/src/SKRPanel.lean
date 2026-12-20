module
public import SKRAttach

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

abbrev FullBlocks := (ℕ × ℕ) → Kern
abbrev PinPanel (d : ℕ) := (Fin d × Fin d) → Kern
abbrev MarkedPanel (d : ℕ) := PinPanel d × (↥Band × ↥Band)

def panelRead (r : Fin d ↪ ℕ) (B : FullBlocks) : PinPanel d :=
  fun j => B (r j.1,r j.2)

def markedRead (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (x : CloneRetained) : MarkedPanel d :=
  (panelRead r x.1,x.2 (cloneGlobalMomentKey r l))

def originalRead (β : ℝ) (a : Fin n) (l : Fin m → Fin d)
    (p : Fin d → History n) : MarkedPanel d :=
  (clone_original_full_overlap_panel β p,
    ⟨cloneOriginalSiteMoment β l p a,abs_le.mp (clone_original_site_moment_cap β l a p)⟩,
    ⟨clone_original_actual_empirical_moment β l p,abs_le.mp (clone_empirical_moment_cap (Fin.pos a) β l p)⟩)

theorem panel_continuous (r : Fin d ↪ ℕ) : Continuous (panelRead r) :=
  continuous_pi fun _ => continuous_apply _

theorem marked_continuous (r : Fin d ↪ ℕ) (l : Fin m → Fin d) : Continuous (markedRead r l) :=
  ((panel_continuous r).comp continuous_fst).prodMk ((continuous_apply _).comp continuous_snd)

theorem originalRead_meas (β : ℝ) (a : Fin n) (l : Fin m → Fin d) :
    Measurable (originalRead β a l) := by
  have h : Measurable (clone_original_full_overlap_panel (R:=Fin d) (n:=n) β) :=
    measurable_pi_lambda _ fun j => clone_panel_full_meas β j.1 j.2
  exact h.prodMk ((clone_original_site_moment_meas β l a).subtype_mk.prodMk
    (clone_empirical_moment_meas β l).subtype_mk)

theorem read_marked_finite (hg : 0 ≤ Γ) (hb : 0 < β) (a : Fin n)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) {F : MarkedPanel d → ℝ} (h : Tame F) :
    (∫ x, F (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 0 a).toMeasure) =
    ∫ g : Sample n, ∫ p : Fin d → History n, F (originalRead β a l p)
      ∂Measure.pi (fun _ : Fin d => clonePanelMarked Γ β 0 0 g) ∂disorder n := by
  let κ := cloneOriginalInfiniteKernel (n:=n) hg hb 0 0
  let H := F ∘ originalRead β a l
  have f : Tame H := pair_tame (f:=F) h (originalRead_meas β a l)
  have q : Measurable (fun p : ℕ → History n => fun j => p (r j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  change (∫ x, F (markedRead r l x) ∂((κ ∘ₘ disorder n).map (cloneRetainedActual β a))) = _
  rw [integral_map (f:=fun x => F (markedRead r l x)) (clone_retained_actual_meas β a).aemeasurable
    (h.1.comp (marked_continuous r l).measurable).aestronglyMeasurable]
  change (∫ p, H (fun j => p (r j)) ∂(κ ∘ₘ disorder n)) = _
  rw [clone_integral_markov_comp (disorder n) κ (pair_tame f q)]
  apply integral_congr_ae
  filter_upwards with g
  change (∫ p, H (fun j => p (r j)) ∂cloneOriginalInfinite Γ β 0 0 g) = _
  rw [← integral_map q.aemeasurable f.1.aestronglyMeasurable,clone_actual_finite_replica_map hg hb 0 0 r g]
  rfl

theorem mark_test_limit (h : retainedAlong hg hb N i ρ) {F : CloneRetained → ℝ}
    (f : Continuous F) (a : Tame F) :
    Tendsto (fun k => ∫ x, F x ∂(cloneRetainedLaw hg hb 0 0 (i k)).toMeasure)
      atTop (𝓝 (∫ x, F x ∂ρ.toMeasure)) := by
  obtain ⟨B,b⟩ := a.2
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.2)
    (BoundedContinuousFunction.ofNormedAddCommGroup _ f B fun x => (Real.norm_eq_abs _).trans_le (b x))

theorem retained_label_law (h : retainedAlong hg hb N i ρ)
    (r r' : Fin d ↪ ℕ) (l : Fin m → Fin d) :
    ρ.toMeasure.map (markedRead r l) = ρ.toMeasure.map (markedRead r' l) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have e : Tame (F : MarkedPanel d → ℝ) :=
    ⟨F.continuous.measurable,‖F‖,fun x => (Real.norm_eq_abs _).symm.trans_le
      (BoundedContinuousFunction.norm_coe_le_norm F x)⟩
  have k (u : Fin d ↪ ℕ) := mark_test_limit h (F.continuous.comp (marked_continuous u l))
    (pair_tame (f:=(F : MarkedPanel d → ℝ)) e (marked_continuous u l).measurable)
  rw [integral_map (marked_continuous r l).measurable.aemeasurable e.1.aestronglyMeasurable,
    integral_map (marked_continuous r' l).measurable.aemeasurable e.1.aestronglyMeasurable]
  apply tendsto_nhds_unique (k r)
  apply (k r').congr
  intro j
  exact (read_marked_finite hg hb (i j) r' l e).trans (read_marked_finite hg hb (i j) r l e).symm

-- REPORTS
end SK
end
end
#check SK.panel_continuous
#print axioms SK.panel_continuous
#check SK.marked_continuous
#print axioms SK.marked_continuous
#check SK.originalRead_meas
#print axioms SK.originalRead_meas
#check SK.read_marked_finite
#print axioms SK.read_marked_finite
#check SK.mark_test_limit
#print axioms SK.mark_test_limit
#check SK.retained_label_law
#print axioms SK.retained_label_law
