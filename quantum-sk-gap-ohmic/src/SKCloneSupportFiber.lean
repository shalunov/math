module
public import SKCloneAnnealedConstrainedTail
public import SKCloneRetainedWindowTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction RealInnerProductSpace
namespace SK

variable {n d m : ℕ} {Γ β : ℝ}

def cloneGlobalMomentKey (r : Fin d ↪ ℕ) (l : Fin m→Fin d) : CloneMomentKey :=
  ⟨m,fun j=>r (l j)⟩

def cloneRetainedGroupWindowAbove (r : Fin d ↪ ℕ) (l : Fin m→Fin d)
    (D : Fin d×Fin d→Kern) (ε b : ℝ) : Set CloneRetained :=
  {x | ∀ j : Fin d×Fin d,‖x.1 (r j.1,r j.2)-D j‖<ε} ∩
    {x | b<(x.2 (cloneGlobalMomentKey r l)).2.val}

theorem clone_retained_group_window_above_open (r : Fin d ↪ ℕ) (l : Fin m→Fin d)
    (D : Fin d×Fin d→Kern) (ε b : ℝ) :
    IsOpen (cloneRetainedGroupWindowAbove r l D ε b) := by
  apply IsOpen.inter
  · have e : {x : CloneRetained | ∀ j : Fin d×Fin d,‖x.1 (r j.1,r j.2)-D j‖<ε} =
        ⋂ j : Fin d×Fin d,{x : CloneRetained | ‖x.1 (r j.1,r j.2)-D j‖<ε} := by
      ext x; simp
    rw [e]
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt ((((continuous_apply (r j.1,r j.2)).comp
      (continuous_fst : Continuous (Prod.fst : CloneRetained→_))).sub continuous_const).norm) continuous_const
  · exact isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_snd.comp
      ((continuous_apply (cloneGlobalMomentKey r l)).comp continuous_snd)))

theorem clone_retained_window_above_at_original (β : ℝ) (i : Fin n)
    (r : Fin d ↪ ℕ) (l : Fin m→Fin d) (D : Fin d×Fin d→Kern) (ε b : ℝ) :
    (cloneRetainedActual β i) ⁻¹' cloneRetainedGroupWindowAbove r l D ε b =
    (fun p : ℕ→History n=>fun j=>p (r j)) ⁻¹'
      (cloneExactGroupWindow β D ε ∩ {p : Fin d→History n | b<clone_original_actual_empirical_moment β l p}) :=
  rfl

/-- Exact retained open-set probability as an annealed constrained
physical original overlap and mixed-moment event. No preconditioned
or independently resampled side is used. -/
theorem clone_retained_window_above_measure (hΓ : 0≤Γ) (hβ : 0<β) (i : Fin n)
    (r : Fin d ↪ ℕ) (l : Fin m→Fin d) (D : Fin d×Fin d→Kern) (ε b : ℝ) :
    (cloneRetainedLaw hΓ hβ 0 0 i : Measure CloneRetained) (cloneRetainedGroupWindowAbove r l D ε b) =
      ∫⁻ g : Sample n, Measure.pi (fun _ : Fin d=>gibbsLoops (energy g) Γ β)
        (cloneExactGroupWindow β D ε ∩ {p : Fin d→History n |
          b<clone_original_actual_empirical_moment β l p}) ∂disorder n := by
  let U := cloneRetainedGroupWindowAbove r l D ε b
  let E := cloneExactGroupWindow (n:=n) β D ε ∩ {p : Fin d→History n |
      b<clone_original_actual_empirical_moment β l p}
  let κ := cloneOriginalInfiniteKernel (n:=n) hΓ hβ 0 0
  have hU := (clone_retained_group_window_above_open r l D ε b).measurableSet
  have hE : MeasurableSet E := (clone_exact_group_window_meas β D ε).inter
    (measurableSet_lt measurable_const (clone_empirical_moment_meas β l))
  have hM : Measurable (fun p : ℕ→History n=>fun j=>p (r j)) :=
    measurable_pi_lambda _ (fun j=>measurable_pi_apply (r j))
  change ((κ ∘ₘ disorder n).map (cloneRetainedActual β i)) U=_
  rw [Measure.map_apply (clone_retained_actual_meas β i) hU,Measure.bind_apply
    ((clone_retained_actual_meas β i) hU) κ.aemeasurable]
  apply lintegral_congr
  intro g
  change cloneOriginalInfinite Γ β 0 0 g ((cloneRetainedActual β i) ⁻¹' U)= _
  rw [clone_retained_window_above_at_original β i r l D ε b,← Measure.map_apply hM hE,
    clone_actual_finite_replica_map hΓ hβ 0 0 r g,clone_marked_zero_exact hΓ hβ g]

/-- Portmanteau converts a vanishing sequence of exact original
finite annealed event probabilities into an exclusion on the
closed support of the common retained law, whenever that event
is an open neighborhood of the point in question. -/
theorem clone_retained_support_fiber_upper_of_tail (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    (r : Fin d ↪ ℕ) (l : Fin m→Fin d) (D : Fin d×Fin d→Kern) (ε b : ℝ)
    (hTail : Tendsto (fun k=>
      ∫⁻ g : Sample (N k), Measure.pi (fun _ : Fin d=>gibbsLoops (energy g) Γ β)
        (cloneExactGroupWindow β D ε ∩ {p : Fin d→History (N k) |
          b<clone_original_actual_empirical_moment β l p}) ∂disorder (N k)) atTop (𝓝 0)) :
    ∀ x∈(ρ : Measure CloneRetained).support,
      (∀ j : Fin d×Fin d,‖x.1 (r j.1,r j.2)-D j‖<ε) →
      (x.2 (cloneGlobalMomentKey r l)).2.val≤b := by
  let U := cloneRetainedGroupWindowAbove r l D ε b
  have hU := clone_retained_group_window_above_open r l D ε b
  have hT : Tendsto (fun k=>(cloneRetainedLaw hΓ hβ 0 0 (i k) : Measure CloneRetained) U)
      atTop (𝓝 0) := by
    exact hTail.congr (fun k=>(clone_retained_window_above_measure hΓ hβ (i k) r l D ε b).symm)
  have hM := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ hU
  rw [hT.liminf_eq] at hM
  have hz : (ρ : Measure CloneRetained) U=0 := nonpos_iff_eq_zero.mp hM
  intro x hx hD
  by_contra! hb
  have hxU : x∈U := ⟨hD,hb⟩
  exact (ne_of_gt ((Measure.mem_support_iff_forall x).1 hx U (hU.mem_nhds hxU))) hz

end SK
end
end
#print axioms SK.clone_retained_window_above_measure
#print axioms SK.clone_retained_support_fiber_upper_of_tail
