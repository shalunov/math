module
public import SKCloneRetainedLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {n : ℕ} {Γ β : ℝ}

theorem clone_infinite_valid_ae (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) (g : Sample n) :
    ∀ᵐ p ∂cloneOriginalInfinite Γ β a K g, ∀ i,valid β 0 (p i).count (p i).tape := by
  have hp : ∀ _ : ℕ, IsProbabilityMeasure (clonePanelMarked Γ β a K g) :=
    fun _=>clone_panel_marked_probability hΓ hβ a K g
  apply ae_all_iff.mpr
  intro i
  exact (@measurePreserving_eval_infinitePi ℕ (fun _=>History n) _
    (fun _=>clonePanelMarked Γ β a K g) hp i).quasiMeasurePreserving.ae
      (clone_marked_valid_ae hΓ hβ a K g)

theorem clone_infinite_count_event (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern)
    (g : Sample n) (i : ℕ) (B : ℝ) :
    cloneOriginalInfinite Γ β a K g ((fun p=>p i)⁻¹' cloneCountBad n B) =
      clonePanelMarked Γ β a K g (cloneCountBad n B) := by
  have hp : ∀ _ : ℕ, IsProbabilityMeasure (clonePanelMarked Γ β a K g) :=
    fun _=>clone_panel_marked_probability hΓ hβ a K g
  unfold cloneOriginalInfinite
  rw [← Measure.map_apply (measurable_pi_apply i) (clone_count_bad_meas n B),
    @Measure.infinitePi_map_eval ℕ (fun _=>History n) _ (fun _=>clonePanelMarked Γ β a K g) hp i]

theorem clone_positive_uniform_mark_cutoff (A : ℝ) {δ : ℝ≥0∞} (hδ : 0<δ) :
    ∃ B : ℝ, 0≤B ∧ A≤B ∧ ENNReal.ofReal (Real.exp (1-(B-A)))≤δ := by
  let d : ℝ≥0∞ := min δ 1
  have h0 : d≠0 := (lt_min hδ (by norm_num)).ne'
  have hd : d≠∞ := ((min_le_right δ 1).trans_lt (by norm_num)).ne
  have hdp := ENNReal.toReal_pos h0 hd
  let B := max 0 (A+1-Real.log d.toReal) + 1 + max A 0
  have hB : A≤B := by dsimp [B]; linarith [le_max_left A (0:ℝ),le_max_left (0:ℝ) (A+1-Real.log d.toReal)]
  refine ⟨B,by dsimp [B]; positivity,hB,?_⟩
  have h : Real.exp (1-(B-A))≤d.toReal := by
    rw [← Real.exp_log hdp,Real.exp_le_exp]
    dsimp [B]
    linarith [le_max_right A (0:ℝ),le_max_right (0:ℝ) (A+1-Real.log d.toReal)]
  exact ((ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal hd)).trans (min_le_left ..)

theorem clone_compact_compl_at_sample (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern)
    (i : Fin n) (B : ℕ→ℝ) (b : ℕ→ℝ≥0∞) (g : Sample n)
    (hcut : ∀ j, clonePanelMarked Γ β a K g (cloneCountBad n (B j))≤b j) :
    cloneOriginalInfinite Γ β a K g ((cloneRetainedActual β i) ⁻¹' (cloneRetainedCompact β B)ᶜ)
        ≤ ∑' j,b j := by
  have hmono : (cloneRetainedActual β i ⁻¹' (cloneRetainedCompact β B)ᶜ) ≤ᵐ[
      cloneOriginalInfinite Γ β a K g]
      (⋃ j,(fun p : ℕ→History n=>p j) ⁻¹' cloneCountBad n (B j)) := by
    filter_upwards [clone_infinite_valid_ae hΓ hβ a K g] with p hp
    intro hz
    by_contra ht
    apply hz
    exact clone_retained_of_count_good β B i p hp
      (fun j hj=>ht (Set.mem_iUnion.mpr ⟨j,hj⟩))
  refine (measure_mono_ae hmono).trans ((measure_iUnion_le _).trans ?_)
  exact ENNReal.tsum_le_tsum fun j=>(clone_infinite_count_event hΓ hβ a K g j (B j)).le.trans (hcut j)

theorem clone_all_mark_bounds_compact (hΓ : 0≤Γ) (hβ : 0<β) (A : ℝ) {ε : ℝ≥0∞}
    (hε : 0<ε) :
    ∃ C : Set CloneRetained, IsCompact C ∧ ∀ (n : ℕ) (a : ℝ) (K : Kern) (i : Fin n),
      cloneMarkJumpCost Γ β a K≤A →
        (cloneRetainedLaw hΓ hβ a K i : Measure CloneRetained) Cᶜ ≤ ε := by
  obtain ⟨b,hb,hbs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose B hB hA hlim using fun j => clone_positive_uniform_mark_cutoff A (hb j)
  refine ⟨cloneRetainedCompact β B,clone_retained_compact hβ B hB,?_⟩
  intro n a K i hMark
  have hn : 1≤(n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Fin.pos i))
  let κ := cloneOriginalInfiniteKernel (n:=n) hΓ hβ a K
  have hm : MeasurableSet (cloneRetainedCompact β B)ᶜ :=
    (clone_retained_compact hβ B hB).isClosed.measurableSet.compl
  change ((κ ∘ₘ disorder n).map (cloneRetainedActual β i)) (cloneRetainedCompact β B)ᶜ≤ε
  rw [Measure.map_apply (clone_retained_actual_meas β i) hm,Measure.bind_apply
    (clone_retained_actual_meas β i hm) κ.aemeasurable]
  have hg (g : Sample n) (j : ℕ) : clonePanelMarked Γ β a K g (cloneCountBad n (B j))≤b j := by
    have hp : IsProbabilityMeasure (clonePanelMarked Γ β a K g) :=
      clone_panel_marked_probability hΓ hβ a K g
    have h₀ := clone_marked_count_tail hΓ hβ a K g (B j)
    have hr : Real.exp (1-(n:ℝ)*(B j-cloneMarkJumpCost Γ β a K))≤Real.exp (1-(B j-A)) := by
      apply Real.exp_le_exp.mpr
      have e : (B j-A)≤(n:ℝ)*(B j-cloneMarkJumpCost Γ β a K) := by
        calc
          B j-A ≤ B j-cloneMarkJumpCost Γ β a K := by linarith only [hMark]
          _ ≤ _ := by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr (hMark.trans (hA j)))
      linarith only [e]
    exact ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr
      (h₀.trans hr)).trans (hlim j)
  refine (lintegral_mono (fun g=>?_) : (∫⁻ g, κ g _ ∂disorder n)≤∫⁻ _ : Sample n, ε ∂disorder n).trans_eq ?_
  · exact (clone_compact_compl_at_sample hΓ hβ a K i B b g (hg g)).trans hbs.le
  simp

/-- For any bounded mark sequence, an actual original SK ensemble
    has one common limit retaining its entire STRONG Hilbert overlap
    array and all tested inserted/empirical tuples. Independent
    subsequences for different observables are not used. -/
theorem clone_original_retained_extract (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (a : ℕ→ℝ) (K : ℕ→Kern) (i : ∀ m, Fin (N m))
    (A : ℝ) (hA : ∀ m,cloneMarkJumpCost Γ β (a m) (K m)≤A) :
    ∃ (φ : ℕ→ℕ) (ρ : ProbabilityMeasure CloneRetained), StrictMono φ ∧
      Tendsto (fun m=>cloneRetainedLaw hΓ hβ (a (φ m)) (K (φ m)) (i (φ m))) atTop (𝓝 ρ) := by
  let μ := fun m=>cloneRetainedLaw hΓ hβ (a m) (K m) (i m)
  have ht : IsTightMeasureSet {((ν : ProbabilityMeasure CloneRetained) : Measure CloneRetained) | ν ∈ Set.range μ} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    obtain ⟨C,hC,hclip⟩ := clone_all_mark_bounds_compact hΓ hβ A hε
    refine ⟨C,hC,?_⟩
    rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
    exact hclip (N m) (a m) (K m) (i m) (hA m)
  have hclosed : IsCompact (closure (Set.range μ)) := isCompact_closure_of_isTightMeasureSet ht
  obtain ⟨ρ,hρ,φ,hφ,t⟩ := hclosed.isSeqCompact (fun m : ℕ=>subset_closure (mem_range_self m))
  exact ⟨φ,ρ,hφ,t⟩

/-- Original finite tested convergence, under the one common
    actual subsequence, for any bounded continuous test of retained
    overlaps and empirical and physical site moments together. -/
theorem clone_original_retained_tests (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (a : ℕ→ℝ) (K : ℕ→Kern) (i : ∀ m, Fin (N m))
    (A : ℝ) (hA : ∀ m,cloneMarkJumpCost Γ β (a m) (K m)≤A) :
    ∃ (φ : ℕ→ℕ) (ρ : ProbabilityMeasure CloneRetained), StrictMono φ ∧
      ∀ F : CloneRetained→ᵇℝ, Tendsto
        (fun m=>∫ x,F x ∂(cloneRetainedLaw hΓ hβ (a (φ m)) (K (φ m)) (i (φ m)) : Measure CloneRetained))
        atTop (𝓝 (∫ x,F x ∂(ρ : Measure CloneRetained))) := by
  obtain ⟨φ,ρ,hm,h⟩ := clone_original_retained_extract hΓ hβ N a K i A hA
  exact ⟨φ,ρ,hm,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h⟩

end SK
end
end
#print axioms SK.clone_all_mark_bounds_compact
#print axioms SK.clone_original_retained_extract
#print axioms SK.clone_original_retained_tests
