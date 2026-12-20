module
public import SKRHits
public import SKClonePrimalMarkedFiberDisintegration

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

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

open TopologicalSpace
variable {K : Kern}

theorem clone_primal_marked_retained_label_law (h : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (r r' : Fin d ↪ ℕ) (l : Fin m → Fin d) :
    ρ.toMeasure.map (markedRead r l) = ρ.toMeasure.map (markedRead r' l) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have e : Tame (F : MarkedPanel d → ℝ) :=
    ⟨F.continuous.measurable,‖F‖,fun x => (Real.norm_eq_abs _).symm.trans_le
      (BoundedContinuousFunction.norm_coe_le_norm F x)⟩
  have k (u : Fin d ↪ ℕ) := clone_primal_marked_mark_test_limit h (F.continuous.comp (marked_continuous u l))
    (pair_tame (f:=(F : MarkedPanel d → ℝ)) e (marked_continuous u l).measurable)
  rw [integral_map (marked_continuous r l).measurable.aemeasurable e.1.aestronglyMeasurable,
    integral_map (marked_continuous r' l).measurable.aemeasurable e.1.aestronglyMeasurable]
  apply tendsto_nhds_unique (k r)
  apply (k r').congr
  intro j
  exact (clone_primal_marked_read_marked_finite K hg hb (i j) r' l e).trans (clone_primal_marked_read_marked_finite K hg hb (i j) r l e).symm

theorem clone_primal_marked_panel_law (h : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ)) (r s : Fin d ↪ ℕ) :
    (ρ.toMeasure.map Prod.fst).map (panelRead r) =
    (ρ.toMeasure.map Prod.fst).map (panelRead s) := by
  have b := congrArg (fun m : Measure (MarkedPanel d) => m.map Prod.fst)
    (clone_primal_marked_retained_label_law h r s (Fin.elim0 : Fin 0 → Fin d))
  rw [Measure.map_map measurable_fst (marked_continuous _ _).measurable,
    Measure.map_map measurable_fst (marked_continuous _ _).measurable] at b
  rw [Measure.map_map (panel_continuous _).measurable measurable_fst,
    Measure.map_map (panel_continuous _).measurable measurable_fst]
  exact b

theorem clone_primal_marked_block_preserving (h : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ)) (r : ℕ ↪ ℕ) :
    MeasurePreserving (shiftBlocks r) (ρ.toMeasure.map Prod.fst) (ρ.toMeasure.map Prod.fst) := by
  refine ⟨(shift_blocks_cont r).measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  apply tendsto_nhds_unique (block_pad_integral _ F)
  apply (block_pad_integral _ F).congr
  intro n
  let p := initialPins n
  rw [← integral_map (panel_continuous _).measurable.aemeasurable
      (panelWeight F _).continuous.aestronglyMeasurable,
      ← integral_map (panel_continuous _).measurable.aemeasurable
      (panelWeight F _).continuous.aestronglyMeasurable,
      Measure.map_map (panel_continuous _).measurable (shift_blocks_cont r).measurable,
      clone_primal_marked_panel_law h p (p.trans r)]
  rfl

theorem clone_primal_marked_cut_mass (h : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ)) (a j : ℕ) (t : ℝ) :
    (ρ.toMeasure.map Prod.fst) (radiusCut hb a t) ≤ (ρ.toMeasure.map Prod.fst) (radiusCut hb j t) := by
  let r := (Equiv.swap a j).toEmbedding
  have s := cut_shift hb r j t
  rw [show r j = a from Equiv.swap_apply_right a j] at s
  exact (measure_mono s).trans_eq ((clone_primal_marked_block_preserving h r).measure_preimage
    (cut_closed hb j t).measurableSet.nullMeasurableSet)

theorem clone_primal_marked_cut_shift_ae (h : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ)) (r : ℕ ↪ ℕ) (j : ℕ) (t : ℝ) :
    ∀ᵐ A ∂ρ.toMeasure.map Prod.fst, shiftBlocks r A ∈ radiusCut hb j t →
      A ∈ radiusCut hb (r j) t := by
  have b := (clone_primal_marked_block_preserving h r).measure_preimage (cut_closed hb j t).measurableSet.nullMeasurableSet
  have e := ae_eq_of_subset_of_measure_ge (cut_shift hb r j t)
    (b.trans_le (clone_primal_marked_cut_mass h j (r j) t)) (cut_closed hb _ _).measurableSet.nullMeasurableSet
    (measure_ne_top _ _)
  filter_upwards [e] with A hA
  exact fun k => (iff_of_eq hA).mpr k

theorem clone_primal_marked_marked_return (h : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (hReg : ∀ᵐ x ∂ρ.toMeasure,∀ j,dualRegular hb x j) (r : ℕ ↪ ℕ) (j : ℕ) (a b : ℝ) :
    ∀ᵐ x ∂ρ.toMeasure, cloneActualDualRadius hb x j ∈ Set.Ioc a b →
    ∀ U ∈ 𝓝 x.1, ∃ᶠ k in atTop, (shiftBlocks r)^[k] x.1 ∈ U ∧
      cloneActualDualRadius hb x (r^[k] j) ∈ Set.Ioc a b := by
  let S := radiusCut hb j b \ radiusCut hb j a
  have m : MeasurableSet S := (cut_closed hb _ _).measurableSet.diff (cut_closed hb _ _).measurableSet
  have c : ∀ V ∈ countableBasis FullBlocks, ∀ᵐ A ∂ρ.toMeasure.map Prod.fst, A ∈ V ∩ S →
      ∃ᶠ k in atTop, (shiftBlocks r)^[k] A ∈ V ∩ S := fun V hv =>
    (clone_primal_marked_block_preserving h r).conservative.ae_mem_imp_frequently_image_mem
      ((isOpen_of_mem_countableBasis hv).measurableSet.inter m).nullMeasurableSet
  filter_upwards [hReg,ae_of_ae_map measurable_fst.aemeasurable
    ((ae_ball_iff (countable_countableBasis FullBlocks)).mpr c),ae_of_ae_map measurable_fst.aemeasurable
    (ae_all_iff.mpr fun k => clone_primal_marked_cut_shift_ae h (pinPower r k) j b)] with x p d w
  intro u U hU
  obtain ⟨V,v,z,e⟩ := (isBasis_countableBasis FullBlocks).mem_nhds_iff.mp hU
  have y : x.1 ∈ S := ⟨(cut_interval (p j) _).mpr u.2,
    fun l => u.1.not_ge ((cut_interval (p j) _).mp l)⟩
  apply (d V v ⟨z,y⟩).mono
  rintro k ⟨k₁,k₂,k₃⟩
  rw [pin_power_shift] at k₂ k₃
  refine ⟨e k₁,lt_of_not_ge fun t => ?_,(cut_interval (p _) _).mp (w k k₂)⟩
  exact k₃ (cut_shift hb (pinPower r k) j a ((cut_interval (p _) _).mpr t))

theorem clone_primal_marked_fine_return (h : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (hReg : ∀ᵐ x ∂ρ.toMeasure,∀ j,dualRegular hb x j) (j : ℕ) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ n : ℕ, ∀ U ∈ 𝓝 x.1, ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ, 0 < k ∧ (shiftBlocks (movePin j n))^[k] x.1 ∈ U ∧
      dist (cloneActualDualRadius hb x ((movePin j n)^[k] j)) (cloneActualDualRadius hb x j) < ε := by
  apply ae_all_iff.mpr
  intro n
  filter_upwards [ae_all_iff.mpr fun a : ℚ => ae_all_iff.mpr fun b : ℚ =>
    clone_primal_marked_marked_return h hReg (movePin j n) j a b] with x p
  intro U u ε l
  let s := cloneActualDualRadius hb x j
  obtain ⟨a,aa,ab⟩ := exists_rat_btwn (show s-ε < s by linarith)
  obtain ⟨b,ba,bb⟩ := exists_rat_btwn (show s < s+ε by linarith)
  obtain ⟨k,⟨w,z,t⟩,v⟩ := ((p a b ⟨ab,ba.le⟩ U u).and_eventually (eventually_gt_atTop 0)).exists
  exact ⟨k,v,w,by rw [Real.dist_eq,abs_lt]; change _ < _ - s ∧ _ - s < _; constructor <;> linarith⟩

theorem clone_primal_marked_marked_neighbors (h : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (hReg : ∀ᵐ x ∂ρ.toMeasure,∀ j,dualRegular hb x j) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, markedNeighbors hb x j := by
  apply ae_all_iff.mpr
  intro a
  filter_upwards [clone_primal_marked_fine_return h hReg a,hReg] with x hx d
  obtain ⟨U,u⟩ := (𝓝 x.1).exists_antitone_basis
  choose k g hk w using fun n => hx n _ (u.mem n) _ (pinError_pos n)
  have z := tendsto_pi_nhds.mp (u.tendsto hk)
  let p := fun n => (movePin a n)^[k n] a
  have r : rowReturn x.1 a p := by
    refine ⟨tendsto_atTop.2 fun l => ?_,?_,fun j v => ?_⟩
    · filter_upwards [eventually_ge_atTop l] with n hn
      have b := pin_escapes a n (k n) (g n)
      unfold p
      omega
    · exact (z (a,a)).congr fun n => block_iterate _ _ _ _ _
    · apply (z (a,j)).congr'
      filter_upwards [eventually_ge_atTop j] with n hn
      rw [block_iterate,pin_fixes a n _ j hn v]
  refine ⟨p,r,Metric.tendsto_nhds.mpr fun ε l => ?_,neighbor_radius (d a) r⟩
  filter_upwards [pinError_limit.eventually (gt_mem_nhds l)] with n hn
  exact (w n).trans hn

end SK
end
end
#print axioms SK.clone_primal_marked_block_preserving
#print axioms SK.clone_primal_marked_marked_neighbors
