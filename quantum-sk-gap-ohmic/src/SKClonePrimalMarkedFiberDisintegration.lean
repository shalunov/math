module
public import SKRFiber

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

variable {K₀ : Kern}

theorem clone_primal_marked_read_marked_finite (K₀ : Kern) (hg : 0 ≤ Γ) (hb : 0 < β) (a : Fin n)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) {F : MarkedPanel d → ℝ} (h : Tame F) :
    (∫ x, F (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 K₀ a).toMeasure) =
    ∫ g : Sample n, ∫ p : Fin d → History n, F (originalRead β a l p)
      ∂Measure.pi (fun _ : Fin d => clonePanelMarked Γ β 0 K₀ g) ∂disorder n := by
  let κ := cloneOriginalInfiniteKernel (n:=n) hg hb 0 K₀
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
  change (∫ p, H (fun j => p (r j)) ∂cloneOriginalInfinite Γ β 0 K₀ g) = _
  rw [← integral_map q.aemeasurable f.1.aestronglyMeasurable,clone_actual_finite_replica_map hg hb 0 K₀ r g]
  rfl

theorem clone_primal_marked_mark_test_limit (h : Tendsto (fun k => cloneRetainedLaw hg hb 0 K₀ (i k)) atTop (𝓝 ρ)) {F : CloneRetained → ℝ}
    (f : Continuous F) (a : Tame F) :
    Tendsto (fun k => ∫ x, F x ∂(cloneRetainedLaw hg hb 0 K₀ (i k)).toMeasure)
      atTop (𝓝 (∫ x, F x ∂ρ.toMeasure)) := by
  obtain ⟨B,b⟩ := a.2
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
    (BoundedContinuousFunction.ofNormedAddCommGroup _ f B fun x => (Real.norm_eq_abs _).trans_le (b x))

theorem clone_primal_marked_paired_panel_test (h : Tendsto (fun k => cloneRetainedLaw hg hb 0 K₀ (i k)) atTop (𝓝 ρ))
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    (∫ x, F (panelRead r x.1) * labelMoment true (cloneGlobalMomentKey r l) x ∂ρ.toMeasure) =
    ∫ x, F (panelRead r x.1) * labelMoment false (cloneGlobalMomentKey r l) x ∂ρ.toMeasure := by
  let A := fun (b : Bool) (z : MarkedPanel d) => F z.1 * panelMoment b z
  have k (b : Bool) := clone_primal_marked_mark_test_limit h (((F.continuous.comp continuous_fst).mul
      (panel_moment_cont b d)).comp (marked_continuous r l))
    (pair_tame (f:=A b) (panel_weight_tame F b) (marked_continuous r l).measurable)
  apply tendsto_nhds_unique (k true)
  apply (k false).congr
  intro j
  change (∫ x, A false (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 K₀ (i j)).toMeasure) =
    ∫ x, A true (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 K₀ (i j)).toMeasure
  rw [clone_primal_marked_read_marked_finite K₀ hg hb (i j) r l (panel_weight_tame F false),
    clone_primal_marked_read_marked_finite K₀ hg hb (i j) r l (panel_weight_tame F true)]
  symm
  exact clone_actual_site_restoration_to_empirical hg hb 0 K₀ l F
    (F.continuous.measurable.comp (measurable_pi_lambda _ (fun a => clone_panel_full_meas β a.1 a.2)))
    (norm_nonneg F) (fun _ => (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _)) (i j)

theorem clone_primal_marked_paired_full_test (h : Tendsto (fun k => cloneRetainedLaw hg hb 0 K₀ (i k)) atTop (𝓝 ρ)) (k : CloneMomentKey) (F : FullBlocks →ᵇ ℝ) :
    (∫ x, F x.1 * labelMoment true k x ∂ρ.toMeasure) =
    ∫ x, F x.1 * labelMoment false k x ∂ρ.toMeasure := by
  apply tendsto_nhds_unique (panel_weight_limit ρ F true k)
  apply (panel_weight_limit ρ F false k).congr'
  obtain ⟨m,l⟩ := k
  filter_upwards [eventually_all.mpr (fun j => eventually_gt_atTop (l j))] with n hn
  exact (clone_primal_marked_paired_panel_test h (initialPins n) (fun j : Fin m => ⟨l j,hn j⟩) (panelWeight F n)).symm

theorem clone_primal_marked_conditional_all_blocks (h : Tendsto (fun k => cloneRetainedLaw hg hb 0 K₀ (i k)) atTop (𝓝 ρ)) (k : CloneMomentKey) :
    ρ.toMeasure[labelMoment true k | blockField] =ᵐ[ρ.toMeasure]
    ρ.toMeasure[labelMoment false k | blockField] :=
  clone_conditional_mean_from_continuous_test ρ.toMeasure measurable_fst (label_cont true k).measurable
    (label_cont false k).measurable (label_cap true k) (label_cap false k) (clone_primal_marked_paired_full_test h k)

theorem clone_primal_marked_on_fiber (h : Tendsto (fun k => cloneRetainedLaw hg hb 0 K₀ (i k)) atTop (𝓝 ρ)) : ∀ᵐ x ∂ρ.toMeasure, onFiber ρ x := by
  have b : ∀ᵐ x ∂ρ.toMeasure.map Prod.fst ⊗ₘ tableLaw ρ, x ∈ ρ.toMeasure.support := by
    rw [table_exact]
    exact Measure.support_mem_ae
  refine Eventually.and (ae_of_ae_map measurable_fst.aemeasurable (Measure.ae_ae_of_ae_compProd b))
    (ae_all_iff.mpr fun k => ?_)
  have t : Integrable (labelMoment false k) ρ.toMeasure :=
    (integrable_const (1:ℝ)).mono' (label_cont false k).aestronglyMeasurable
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (label_cap false k x))
  exact (clone_primal_marked_conditional_all_blocks h k).trans (condExp_ae_eq_integral_condDistrib
    measurable_fst measurable_snd.aemeasurable (f:=fun u : TestTable => (u k).2.val)
    (by fun_prop) t)

end SK
end
end
#print axioms SK.clone_primal_marked_on_fiber
