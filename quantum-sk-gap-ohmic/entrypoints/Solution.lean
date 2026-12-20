module

public import QuantumSKPalomarStatement
public import SKOriginalArticle21
public import SKCloneSiteRenameFree
public import SKClonePhysicalWindowEntry
public import SKArticleLeftStrongSupport

/-!
Source-only standalone transport candidate. The protected Challenge imports
only Mathlib and is never imported here. The native article is the concrete
original Gaussian result checked by the stock 4.33.1 kernel; this file still
needs the independently ported 4.35.0 sources and Comparator.
-/

/-!
Solution-only, uncompiled. Place after protected statement definitions and the
native import SKHistory (or a verified importer of SKHistory). Do not import
this file or the native project from Challenge. No retained-law equality here.
-/
@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace Paper1Palomar

set_option backward.isDefEq.respectTransparency false in
/-- Carrier uses exactly the same labelled tuple at every jump count. Test
definitional equality first; a recursive proof needs no cross-model hypothesis. -/
theorem left_tape_carrier_eq (n k : ℕ) : LeftTape n k = SK.Tape n k := by
  first
  | rfl
  | induction k with
    | zero => rfl
    | succ k ih =>
      change (Fin n × ℝ × LeftTape n k) = (Fin n × ℝ × SK.Tape n k)
      rw [ih]

set_option backward.isDefEq.respectTransparency false in
/-- Identity on every site and jump time, with the actual recursive measurable
spaces. Unlike a bare type cast, both measurable directions are explicit. -/
def leftTapeMeasEquiv (n : ℕ) : (k : ℕ) → LeftTape n k ≃ᵐ SK.Tape n k
  | 0 => MeasurableEquiv.refl Unit
  | k + 1 => (MeasurableEquiv.refl (Fin n)).prodCongr
      ((MeasurableEquiv.refl ℝ).prodCongr (leftTapeMeasEquiv n k))

theorem left_tape_equiv_zero (n : ℕ) :
    leftTapeMeasEquiv n 0 (show LeftTape n 0 from ()) = () := rfl

set_option backward.isDefEq.respectTransparency false in
theorem left_tape_equiv_succ (n k : ℕ) (i : Fin n) (t : ℝ)
    (w : LeftTape n k) :
    leftTapeMeasEquiv n (k + 1) (show LeftTape n (k + 1) from (i, t, w)) =
      (show SK.Tape n (k + 1) from (i, t, leftTapeMeasEquiv n k w)) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem left_tape_equiv_symm_succ (n k : ℕ) (i : Fin n) (t : ℝ)
    (w : SK.Tape n k) :
    (leftTapeMeasEquiv n (k + 1)).symm (show SK.Tape n (k + 1) from (i, t, w)) =
      (show LeftTape n (k + 1) from (i, t, (leftTapeMeasEquiv n k).symm w)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Establish actual SFinite product inputs rather than using a typeclass
axiom on a non-probability path-count measure. This includes β≤0. -/
theorem left_base_tape_finite (n : ℕ) (β : ℝ) (k : ℕ) :
    IsFiniteMeasure (leftBaseTape n β k) := by
  induction k with
  | zero =>
    change IsFiniteMeasure (Measure.dirac () : Measure Unit)
    infer_instance
  | succ k ih =>
    letI : IsFiniteMeasure (leftBaseTape n β k) := ih
    let h : Measure ℝ := volume.restrict (Ioo 0 β)
    letI : IsFiniteMeasure h := ⟨by
      change volume.restrict (Ioo 0 β) univ < ∞
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
    change IsFiniteMeasure ((Measure.count (α := Fin n)).prod (h.prod (leftBaseTape n β k)))
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The exact product of counting measure and restricted ordinary Lebesgue
on the calendar slots. The transport does not alter the time order or
insert an unstated probability normalization. -/
theorem left_base_tape_preserving (n : ℕ) (β : ℝ) (k : ℕ) :
    MeasurePreserving (leftTapeMeasEquiv n k) (leftBaseTape n β k) (SK.baseTape n β k) := by
  induction k with
  | zero =>
    change MeasurePreserving (id : Unit → Unit) (Measure.dirac ()) (Measure.dirac ())
    exact MeasurePreserving.id _
  | succ k ih =>
    let h : Measure ℝ := volume.restrict (Ioo 0 β)
    letI : IsFiniteMeasure h := ⟨by
      change volume.restrict (Ioo 0 β) univ < ∞
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
    letI : IsFiniteMeasure (leftBaseTape n β k) := left_base_tape_finite n β k
    let a : Measure (Fin n) := Measure.count
    change MeasurePreserving
      (Prod.map (id : Fin n → Fin n)
        (Prod.map (id : ℝ → ℝ) (leftTapeMeasEquiv n k)))
      (a.prod (h.prod (leftBaseTape n β k)))
      (a.prod (h.prod (SK.baseTape n β k)))
    exact (MeasurePreserving.id a).prod ((MeasurePreserving.id h).prod ih)

theorem left_base_tape_map (n : ℕ) (β : ℝ) (k : ℕ) :
    (leftBaseTape n β k).map (leftTapeMeasEquiv n k) = SK.baseTape n β k :=
  (left_base_tape_preserving n β k).map_eq

theorem left_flip_eq_native {n : ℕ} (i : Fin n) (x : LeftCube n) :
    leftFlip i x = Micro.flip i x := rfl

theorem left_finish_eq_native {n k : ℕ} (x : LeftCube n) (w : LeftTape n k) :
    leftFinish x k w = SK.finish x k (leftTapeMeasEquiv n k w) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change Fin n × ℝ × LeftTape n k at w
    obtain ⟨i, u, v⟩ := w
    simp only [left_tape_equiv_succ, leftFinish, SK.finish, left_flip_eq_native]
    exact ih _ v

set_option backward.isDefEq.respectTransparency false in
theorem left_path_at_eq_native {n k : ℕ} (t : ℝ) (x : LeftCube n) (w : LeftTape n k) :
    leftPathAt t x k w = SK.pathAt t x k (leftTapeMeasEquiv n k w) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change Fin n × ℝ × LeftTape n k at w
    obtain ⟨i, u, v⟩ := w
    by_cases ht : t < u
    · simp only [left_tape_equiv_succ, leftPathAt, SK.pathAt, if_pos ht]
    · simp only [left_tape_equiv_succ, leftPathAt, SK.pathAt, if_neg ht, left_flip_eq_native]
      exact ih _ v

set_option backward.isDefEq.respectTransparency false in
theorem left_dyson_weight_eq_native {n k : ℕ}
    (d : LeftCube n → ℝ) (Γ β s : ℝ) (x : LeftCube n) (w : LeftTape n k) :
    leftDysonWeight d Γ β s x k w =
      SK.dyWeight d Γ β s x k (leftTapeMeasEquiv n k w) := by
  induction k generalizing s x with
  | zero => rfl
  | succ k ih =>
    change Fin n × ℝ × LeftTape n k at w
    obtain ⟨i, u, v⟩ := w
    by_cases ht : s < u ∧ u < β
    · simp only [left_tape_equiv_succ, leftDysonWeight, SK.dyWeight, if_pos ht,
        left_flip_eq_native, leftStay, SK.stay, ih]
    · simp only [left_tape_equiv_succ, leftDysonWeight, SK.dyWeight, if_neg ht]

theorem left_closed_weight_eq_native {n k : ℕ}
    (d : LeftCube n → ℝ) (Γ β : ℝ) (x : LeftCube n) (w : LeftTape n k) :
    leftClosedWeight d Γ β x k w = SK.closedWeight d Γ β x k (leftTapeMeasEquiv n k w) := by
  rw [leftClosedWeight, SK.closedWeight, left_finish_eq_native, left_dyson_weight_eq_native]

theorem left_record_measurable {n : ℕ} (x : LeftCube n) (k : ℕ) :
    Measurable (leftRecord x k) :=
  measurable_iff_le_map.mpr ((iInf_le _ x).trans (iInf_le _ k))

theorem left_history_measurable_of_records {n : ℕ} {A : Type*} [MeasurableSpace A]
    {F : LeftHistory n → A} (h : ∀ x k, Measurable (fun w => F (leftRecord x k w))) :
    Measurable F := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro x
  exact MeasurableSpace.measurableSet_iInf.mpr fun k => h x k hS

def leftHistoryToNative {n : ℕ} (p : LeftHistory n) : SK.History n :=
  SK.record p.start p.count (leftTapeMeasEquiv n p.count p.tape)

def nativeHistoryToLeft {n : ℕ} (p : SK.History n) : LeftHistory n :=
  leftRecord p.start p.count ((leftTapeMeasEquiv n p.count).symm p.tape)

theorem left_history_to_native_measurable (n : ℕ) : Measurable (leftHistoryToNative (n := n)) := by
  apply left_history_measurable_of_records
  intro x k
  exact (SK.measurable_record x k).comp (leftTapeMeasEquiv n k).measurable

theorem native_history_to_left_measurable (n : ℕ) : Measurable (nativeHistoryToLeft (n := n)) := by
  apply SK.histories
  intro x k
  exact (left_record_measurable x k).comp (leftTapeMeasEquiv n k).symm.measurable

/-- Transport the tagged record, not just its spin path. The inverse puts
back the exact starting configuration, jump count and every tape label. -/
def leftHistoryMeasEquiv (n : ℕ) : LeftHistory n ≃ᵐ SK.History n where
  toFun := leftHistoryToNative
  invFun := nativeHistoryToLeft
  left_inv := by
    rintro ⟨x, k, w⟩
    change leftRecord x k ((leftTapeMeasEquiv n k).symm (leftTapeMeasEquiv n k w)) = leftRecord x k w
    rw [(leftTapeMeasEquiv n k).symm_apply_apply]
  right_inv := by
    rintro ⟨x, k, w⟩
    change SK.record x k (leftTapeMeasEquiv n k ((leftTapeMeasEquiv n k).symm w)) = SK.record x k w
    rw [(leftTapeMeasEquiv n k).apply_symm_apply]
  measurable_toFun := left_history_to_native_measurable n
  measurable_invFun := native_history_to_left_measurable n

theorem left_history_equiv_record {n : ℕ} (x : LeftCube n) (k : ℕ) (w : LeftTape n k) :
    leftHistoryMeasEquiv n (leftRecord x k w) =
      SK.record x k (leftTapeMeasEquiv n k w) := rfl

theorem left_history_equiv_inverse_record {n : ℕ} (x : LeftCube n) (k : ℕ) (w : SK.Tape n k) :
    (leftHistoryMeasEquiv n).symm (SK.record x k w) =
      leftRecord x k ((leftTapeMeasEquiv n k).symm w) := rfl

theorem left_history_equiv_path_eq_native {n : ℕ} (p : LeftHistory n) (t : ℝ) :
    leftPathAt t p.start p.count p.tape = SK.spinPath (leftHistoryMeasEquiv n p) t :=
  left_path_at_eq_native t p.start p.tape

theorem left_history_equiv_spin_eq_native {n : ℕ} (p : LeftHistory n) (i : Fin n) (t : ℝ) :
    leftSpin p i t = SK.s (SK.spinPath (leftHistoryMeasEquiv n p) t) i := by
  unfold leftSpin
  rw [left_history_equiv_path_eq_native p t]
  rfl

theorem left_energy_eq_native {n : ℕ} (g : LeftDisorder n) (x : LeftCube n) :
    leftEnergy g x = SK.energy g x := rfl

theorem left_disorder_eq_native (n : ℕ) : leftDisorder n = SK.disorder n := rfl

end Paper1Palomar

end
end

/-!
Solution-side donor only. Intended imports: shared independent Statement
definitions (without the Challenge hole), NativeLeftTapeTransport,
SKCloneSiteRenameFree, SKClonePhysicalWindowEntry, SKArticleLeftStrongSupport.
The exact stock 4.35.0 port has not yet elaborated this donor.
-/
@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical Topology RealInnerProductSpace ProbabilityTheory

namespace Paper1Palomar

set_option backward.isDefEq.respectTransparency false in
/-- Transport the weighted batch at this *same* starting configuration and
this exact jump count. Neither normalization nor disorder enters here. -/
theorem left_weighted_batch_map_native {n : ℕ} (d : LeftCube n → ℝ)
    (Γ β : ℝ) (x : LeftCube n) (k : ℕ) :
    (((leftBaseTape n β k).withDensity (leftClosedWeight d Γ β x k)).map
      (leftRecord x k)).map (leftHistoryMeasEquiv n) = SK.batch d Γ β x k := by
  unfold SK.batch
  rw [Measure.map_map (leftHistoryMeasEquiv n).measurable (left_record_measurable x k)]
  have hcomp : (leftHistoryMeasEquiv n : LeftHistory n → SK.History n) ∘ leftRecord x k =
      SK.record x k ∘ leftTapeMeasEquiv n k := funext (left_history_equiv_record x k)
  rw [hcomp, ← Measure.map_map (SK.measurable_record x k) (leftTapeMeasEquiv n k).measurable]
  rw [SK.clone_map_density_transport (left_base_tape_preserving n β k)
    (SK.closed_meas d Γ β x k) (fun w => (left_closed_weight_eq_native d Γ β x w).symm)]

set_option backward.isDefEq.respectTransparency false in
/-- The entire original raw closed-word mass, with both of the genuine sums. -/
theorem left_loop_mass_map_native {n : ℕ} (d : LeftCube n → ℝ) (Γ β : ℝ) :
    (leftLoopMass d Γ β).map (leftHistoryMeasEquiv n) = SK.loopMass d Γ β := by
  unfold leftLoopMass SK.loopMass SK.fromStart
  rw [Measure.map_sum (leftHistoryMeasEquiv n).measurable.aemeasurable]
  simp_rw [Measure.map_sum (leftHistoryMeasEquiv n).measurable.aemeasurable,
    left_weighted_batch_map_native]

set_option backward.isDefEq.respectTransparency false in
/-- Transport the *scalar* total mass before dividing; no normalization of an
individual calendar and no new partition constant. -/
theorem left_original_partition_mass {n : ℕ} {Γ β : ℝ} (hg : 0 ≤ Γ)
    (hb : 0 < β) (d : LeftCube n → ℝ) :
    (leftLoopMass d Γ β).real univ = Micro.partition (Micro.basis d Γ) β := by
  have hmass := congrArg (fun μ : Measure (SK.History n) => μ univ)
    (left_loop_mass_map_native d Γ β)
  rw [Measure.map_apply (leftHistoryMeasEquiv n).measurable MeasurableSet.univ,
    Set.preimage_univ, SK.partition_mass d hg hb.le] at hmass
  exact (congrArg ENNReal.toReal hmass).trans
    (ENNReal.toReal_ofReal (Micro.partition_pos (Micro.basis d Γ) β).le)

set_option backward.isDefEq.respectTransparency false in
theorem left_gibbs_map_native {n : ℕ} {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β)
    (g : LeftDisorder n) :
    (leftGibbs Γ β g).map (leftHistoryMeasEquiv n) = SK.clonePanelMarked Γ β 0 0 g := by
  have he : leftEnergy g = SK.energy g := funext (left_energy_eq_native g)
  rw [SK.clone_marked_zero_exact hg hb, SK.gibbsLoops, leftGibbs, Measure.map_smul _ (leftHistoryMeasEquiv n).measurable.aemeasurable,
    left_original_partition_mass hg hb, left_loop_mass_map_native, he]

/-- Build the exact probability instance required by the countable conditional
product from the original, source-matched finite normalized Gibbs law. -/
theorem left_gibbs_probability {n : ℕ} {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β)
    (g : LeftDisorder n) : IsProbabilityMeasure (leftGibbs Γ β g) := by
  haveI : IsProbabilityMeasure (SK.clonePanelMarked Γ β 0 0 g) :=
    SK.clone_panel_marked_probability hg hb 0 0 g
  have he := congrArg (fun μ : Measure (SK.History n) => μ univ)
    (left_gibbs_map_native hg hb g)
  rw [Measure.map_apply (leftHistoryMeasEquiv n).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ (μ := SK.clonePanelMarked Γ β 0 0 g)] at he
  exact ⟨he⟩

/-- Relabel every history in the conditional product without changing its
replica index. The inverse preserves the whole tagged history. -/
def leftReplicaMeasEquiv (n : ℕ) : (ℕ → LeftHistory n) ≃ᵐ (ℕ → SK.History n) :=
  MeasurableEquiv.piCongrRight (fun _ : ℕ => leftHistoryMeasEquiv n)

set_option backward.isDefEq.respectTransparency false in
theorem left_conditional_product_map_native {n : ℕ} {Γ β : ℝ} (hg : 0 ≤ Γ)
    (hb : 0 < β) (g : LeftDisorder n) :
    (Measure.infinitePi (fun _ : ℕ => leftGibbs Γ β g)).map (leftReplicaMeasEquiv n) =
      SK.cloneOriginalInfinite Γ β 0 0 g := by
  letI : IsProbabilityMeasure (leftGibbs Γ β g) := left_gibbs_probability hg hb g
  letI : ∀ i : ℕ, IsProbabilityMeasure ((fun _ : ℕ => leftGibbs Γ β g) i) :=
    fun _ => left_gibbs_probability hg hb g
  change (Measure.infinitePi (fun _ : ℕ => leftGibbs Γ β g)).map
      (fun (p : ℕ → LeftHistory n) i => leftHistoryMeasEquiv n (p i)) =
    Measure.infinitePi (fun _ : ℕ => SK.clonePanelMarked Γ β 0 0 g)
  rw [Measure.infinitePi_map_pi _ (fun _ => (leftHistoryMeasEquiv n).measurable)]
  simp only [left_gibbs_map_native hg hb g]

/-- Recover the measurable left kernel by the inverse relabeling, without
choosing a different kernel on a set of disorder samples. -/
theorem left_conditional_product_measurable {n : ℕ} {Γ β : ℝ} (hg : 0 ≤ Γ)
    (hb : 0 < β) :
    Measurable (fun g : LeftDisorder n => Measure.infinitePi (fun _ : ℕ => leftGibbs Γ β g)) := by
  have he : (fun g : LeftDisorder n => Measure.infinitePi (fun _ : ℕ => leftGibbs Γ β g)) =
      (fun g : SK.Sample n =>
        (SK.cloneOriginalInfinite Γ β 0 0 g).map (leftReplicaMeasEquiv n).symm) := by
    funext g
    simpa only [MeasurableEquiv.map_symm_map] using congrArg
      (fun μ : Measure (ℕ → SK.History n) => μ.map (leftReplicaMeasEquiv n).symm)
      (left_conditional_product_map_native hg hb g)
  rw [he]
  exact (Measure.measurable_map _ (leftReplicaMeasEquiv n).symm.measurable).comp
    (SK.clone_original_infinite_meas hg hb 0 0)

set_option backward.isDefEq.respectTransparency false in
/-- The sole Gaussian sample is integrated *outside* the conditional
countable product. The integrands are equal for every particular sample. -/
theorem left_disorder_bind_map_native {n : ℕ} {Γ β : ℝ} (hg : 0 ≤ Γ)
    (hb : 0 < β) :
    ((leftDisorder n).bind (fun g => Measure.infinitePi
      (fun _ : ℕ => leftGibbs Γ β g))).map (leftReplicaMeasEquiv n) =
    SK.cloneOriginalInfiniteKernel hg hb 0 0 ∘ₘ SK.disorder n := by
  ext S hS
  rw [Measure.map_apply (leftReplicaMeasEquiv n).measurable hS,
    Measure.bind_apply (hS.preimage (leftReplicaMeasEquiv n).measurable)
      (left_conditional_product_measurable hg hb).aemeasurable,
    left_disorder_eq_native]
  change _ = (SK.disorder n).bind (SK.cloneOriginalInfinite (n := n) Γ β 0 0) S
  rw [Measure.bind_apply hS (SK.clone_original_infinite_meas hg hb 0 0).aemeasurable]
  exact lintegral_congr (fun g => by
    have eq := congrArg (fun μ : Measure (ℕ → SK.History n) => μ S)
      (left_conditional_product_map_native hg hb g)
    simpa only [Measure.map_apply (leftReplicaMeasEquiv n).measurable hS] using eq)

end Paper1Palomar
end
end

/-!
Solution-side donor only, after the protected definitions (no Challenge hole)
and the preceding NativeLeftTapeTransport / NativeLeftWeightedLaw declarations.
Native top inputs: SKArticleLeftStrongSupport and original ring trace closure.
No Lean process has tested this 4.35.0 source candidate.
-/
@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical Topology RealInnerProductSpace ProbabilityTheory

namespace Paper1Palomar

theorem left_clock_eq_native : leftClock = SK.clock := rfl

set_option backward.isDefEq.respectTransparency false in
theorem left_cross_eq_native {n : ℕ} (β : ℝ) (p r : LeftHistory n) (v : ℝ × ℝ) :
    leftCross β p r v = SK.crossQ β (leftHistoryMeasEquiv n p) (leftHistoryMeasEquiv n r) v := by
  unfold leftCross SK.crossQ
  rw [left_history_equiv_path_eq_native p, left_history_equiv_path_eq_native r,
    show leftOverlap = (SK.overlap : LeftCube n → LeftCube n → ℝ) from rfl]

set_option backward.isDefEq.respectTransparency false in
theorem left_block_eq_native {n : ℕ} (β : ℝ) (p r : LeftHistory n) :
    leftBlock β p r = SK.Rblock β (leftHistoryMeasEquiv n p) (leftHistoryMeasEquiv n r) := by
  unfold leftBlock SK.Rblock
  apply MemLp.toLp_congr
  exact Eventually.of_forall (left_cross_eq_native β p r)

theorem left_time_mean_eq_native {n : ℕ} (β : ℝ) (p : LeftHistory n) (i : Fin n) :
    leftTimeMean β p i = SK.timeMean β i (leftHistoryMeasEquiv n p) := by
  rw [leftTimeMean, left_clock_eq_native, SK.timeMean]
  exact integral_congr_ae <| Eventually.of_forall fun t => by
    exact left_history_equiv_spin_eq_native p i (β * t)

theorem left_site_moment_eq_native {n d : ℕ} (β : ℝ) (r : Fin d → ℕ)
    (p : ℕ → LeftHistory n) (i : Fin n) :
    leftSiteMoment β r p i = SK.cloneOriginalSiteMoment β r (leftReplicaMeasEquiv n p) i := by
  unfold leftSiteMoment SK.cloneOriginalSiteMoment
  exact Finset.prod_congr rfl (fun a _ => left_time_mean_eq_native β (p (r a)) i)

theorem left_empirical_moment_eq_native {n d : ℕ} (β : ℝ) (r : Fin d → ℕ)
    (p : ℕ → LeftHistory n) :
    leftEmpiricalMoment β r p =
      SK.clone_original_actual_empirical_moment β r (leftReplicaMeasEquiv n p) := by
  unfold leftEmpiricalMoment SK.clone_original_actual_empirical_moment
  exact congrArg (fun z : ℝ => z / n) (Finset.sum_congr rfl
    (fun i _ => left_site_moment_eq_native β r p i))

set_option backward.isDefEq.respectTransparency false in
/-- The original array of full L² blocks and BOTH same-array moment panels,
not an equality of just the retained diagonal or its expectations. -/
theorem left_retain_eq_native {n : ℕ} (β : ℝ) (i : Fin n) :
    leftRetain β i = SK.cloneRetainedActual β i ∘ leftReplicaMeasEquiv n := by
  funext p
  apply Prod.ext
  · funext j
    exact left_block_eq_native β (p j.1) (p j.2)
  · funext k
    apply Prod.ext
    · exact Subtype.ext (left_site_moment_eq_native β k.2 p i)
    · exact Subtype.ext (left_empirical_moment_eq_native β k.2 p)

set_option backward.isDefEq.respectTransparency false in
theorem left_retained_measure_eq_native {n : ℕ} {Γ β : ℝ} (hg : 0 ≤ Γ)
    (hb : 0 < β) (i : Fin n) :
    leftRetainedMeasure Γ β i = (SK.cloneRetainedLaw hg hb 0 0 i : Measure SK.CloneRetained) := by
  unfold leftRetainedMeasure SK.cloneRetainedLaw
  rw [left_retain_eq_native β i,
    ← Measure.map_map (SK.clone_retained_actual_meas β i) (leftReplicaMeasEquiv n).measurable,
    left_disorder_bind_map_native hg hb]
  rfl

theorem left_diagonal_eq_native (j : ℕ) :
    leftDiagonal j = SK.originalStrongDiag j := rfl

set_option backward.isDefEq.respectTransparency false in
theorem left_window_value_eq_native (u v : ℝ) (k : ℕ) (D : LeftKern) :
    leftWindowValue u v k D = SK.cloneWindowValue u v k D := rfl

set_option backward.isDefEq.respectTransparency false in
theorem left_retained_pin_eq_native (u v : ℝ) (D : LeftKern) :
    leftRetainedPin u v D = SK.cloneRetainedPin u v D := by
  simp only [leftRetainedPin, SK.cloneRetainedPin, left_window_value_eq_native, leftClip, SK.cloneClip]

theorem left_ticks_eq_native (β : ℝ) : leftTicks β = SK.ticks β := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Compare the two explicit infima on the very same dyadic index set.
No regularity of an arbitrary L² representative is used. -/
theorem left_retained_lag_eq_native {β : ℝ} (hb : 0 < β) (Γ : ℝ)
    (D : LeftKern) (t : ℝ) :
    leftRetainedLag Γ β D t = SK.cloneCanonicalLag Γ hb D t := by
  unfold leftRetainedLag SK.cloneCanonicalLag SK.profile
  refine congrArg (fun f : SK.Tick β → ℝ => ⨅ a, f a) ?_
  funext a
  change leftRetainedPin (0 / β) (a.val / β) D + 2 * Γ * |t - a.val| =
    SK.cloneRetainedPin ((SK.origin hb).val / β) (a.val / β) D + 2 * Γ * |t - a.val|
  rw [left_retained_pin_eq_native, show (SK.origin hb).val = 0 from rfl]

theorem left_thermal_eq_native (β t w : ℝ) : leftThermalKernel β t w = SK.thermal β t w :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The forward phase bridge required by the exact article comparator. The
sequence of Gibbs laws, its weak limit, its selected diagonal, and the spectral
law are kept fixed. Only the representation of each finite measure changes. -/
theorem phaseMatch (Γ β : ℝ) (law : SpectrumP) :
    OriginalArticleStrongPhase Γ β law → SK.OriginalArticleStrongPhase Γ β law := by
  rintro ⟨hg, hb, N, i, ρ, j, D, η, hN, hη, hweak, hs, hnonneg, hfold⟩
  have eq (k : ℕ) : η k = SK.cloneRetainedLaw hg hb 0 0 (i k) :=
    ProbabilityMeasure.toMeasure_injective
      ((hη k).trans (left_retained_measure_eq_native hg hb (i k)))
  have hseq : η = fun k => SK.cloneRetainedLaw hg hb 0 0 (i k) := funext eq
  refine ⟨hg, hb, N, i, ρ, j, D, ⟨hN, ?_⟩, ?_, ⟨inferInstance, hnonneg, ?_⟩⟩
  · rwa [hseq] at hweak
  · simpa only [left_diagonal_eq_native] using hs
  · intro t ht
    simpa only [left_retained_lag_eq_native hb Γ D t, left_thermal_eq_native] using hfold t ht

set_option backward.isDefEq.respectTransparency false in
/-- The converse records exact source correspondence; it adds neither
existence nor uniqueness below the transition. -/
theorem phaseMatch_iff (Γ β : ℝ) (law : SpectrumP) :
    OriginalArticleStrongPhase Γ β law ↔ SK.OriginalArticleStrongPhase Γ β law := by
  refine ⟨phaseMatch Γ β law, ?_⟩
  rintro ⟨hg, hb, N, i, ρ, j, D, ⟨hN, hweak⟩, hs, hfold⟩
  refine ⟨hg, hb, N, i, ρ, j, D, (fun k => SK.cloneRetainedLaw hg hb 0 0 (i k)),
    hN, ?_, hweak, ?_, hfold.support, ?_⟩
  · exact fun k => (left_retained_measure_eq_native hg hb (i k)).symm
  · simpa only [left_diagonal_eq_native] using hs
  · intro t ht
    simpa only [left_retained_lag_eq_native hb Γ D t, left_thermal_eq_native] using hfold.value t ht

end Paper1Palomar
end
end

/- Solution-only draft. NativeVolumeBridge is an implementation obligation,
   not a hypothesis of the final public theorem. Uncompiled. -/
namespace Paper1Palomar
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Topology

def NativeVolumeBridge : Prop :=
  ∀ Γ β : ℝ, 0 < β → ∀ ν : SpectrumP,
    SK.WeakInProb (fun n : ℕ => SK.bondLaw (n+1))
      (fun n => SK.bondSpectrum (Nat.succ_pos n) Γ β) ν →
    WeakInProb (fun n : ℕ => bondLaw (n+1))
      (fun n => bondSpectrum (Nat.succ_pos n) Γ β) ν

abbrev nativeThreshold : ℝ :=
  SKCold.PhysicalCapThreshold SKCold.originalTelegraphRateMeasure

theorem articleRightAt_of_native (volumeMatch : NativeVolumeBridge)
    {Γ : ℝ} {ν : SpectrumP}
    (h : SK.ArticleRightAt SKCold.originalTelegraphRateMeasure Γ ν) :
    ArticleRightAt nativeThreshold Γ ν := by
  refine ⟨?_, h.nonnegative_frequency, h.density_dominated, h.density_exists,
    h.no_elastic, h.hard_local_gap, ?_⟩
  · obtain ⟨u, hu, hcold⟩ := h.volume_then_cold
    exact ⟨u, fun β hb => volumeMatch Γ β hb (u β) (hu β hb), hcold⟩
  · intro hΓ
    obtain ⟨P, v, c⟩ := h.critical hΓ
    refine ⟨P, v, c.static_eq_one, c.proper_finite, c.proper_fourier,
      c.coefficient_pos, c.coefficient_moment, c.reciprocal_limit,
      c.susceptibility_limit, c.cumulative_limit, ?_, c.resolved_density_local_L1⟩
    apply c.autocorrelation_limit.congr
    intro t
    exact congrArg (fun z : ℝ => t^2*z) (h.physical_autocorrelation t)

end
end Paper1Palomar

/-!
Solution-only finite-spectrum transport for Paper #1. Source draft, uncompiled.
Append after the standalone definitions and NativeRightBridge.lean.inc, with the
native article/SK definitions imported by Solution. Never append to Challenge.
-/

namespace Paper1Palomar

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

section FiniteSpectrumTransport

variable {n : ℕ} (Γ β : ℝ) (J : Bonds n)

theorem standalone_bondLaw_eq (n : ℕ) : bondLaw n = SK.bondLaw n := by
  unfold bondLaw SK.bondLaw
  rfl

theorem standalone_bondLaw_probability (n : ℕ) : IsProbabilityMeasure (bondLaw n) := by
  rw [standalone_bondLaw_eq]
  exact SK.bondProb n

theorem standalone_NonnegFreq_iff (ν : SpectrumP) :
    NonnegFreq ν ↔ SK.NonnegFreq ν := by
  unfold NonnegFreq SK.NonnegFreq
  rfl

theorem standalone_WeakInProb_iff {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (v : ∀ n, Ω n → SpectrumP) (ν : SpectrumP) :
    WeakInProb P v ν ↔ SK.WeakInProb P v ν := by
  unfold WeakInProb SK.WeakInProb SK.SmallEvent
  rfl

private theorem standalone_longitudinalEnergy_eq (x : SpinConfig n) :
    longitudinalEnergy J x = SK.potential J x := by
  unfold longitudinalEnergy SK.potential
  simp only [SK.bond, spinSign, SK.s]

private theorem standalone_pauliX_eq (i : Fin n) : pauliX i = Micro.X i := by
  unfold pauliX Micro.X flipSpin Micro.flip
  rfl

private theorem standalone_pauliZ_eq (i : Fin n) : pauliZ i = Micro.Z i := by
  unfold pauliZ Micro.Z Micro.sign
  rfl

/-- The Gaussian diagonal and the transverse spin flips agree literally. -/
theorem standalone_hamiltonian_eq : hamiltonian Γ J = Micro.ham (SK.potential J) Γ := by
  unfold hamiltonian Micro.ham Micro.D Micro.K
  simp only [standalone_longitudinalEnergy_eq, standalone_pauliX_eq]

/-- The very same Mathlib eigenframe is used when the underlying Hermitian
matrix agrees; equality uses proof irrelevance, not spectral simplicity. -/
private theorem sameHermitianFrame_of_eq {A B : SpinMatrix n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues = hB.eigenvalues ∧ hA.eigenvectorUnitary = hB.eigenvectorUnitary := by
  subst B
  exact ⟨rfl, rfl⟩

private theorem standalone_energyLevel_eq :
    energyLevel Γ J = (Micro.basis (SK.potential J) Γ).E := by
  change (hamiltonian_hermitian Γ J).eigenvalues =
    (Micro.hermitian (SK.potential J) Γ).eigenvalues
  exact (sameHermitianFrame_of_eq (hamiltonian_hermitian Γ J)
    (Micro.hermitian (SK.potential J) Γ) (standalone_hamiltonian_eq Γ J)).1

private theorem standalone_eigenUnitary_eq :
    (hamiltonian_hermitian Γ J).eigenvectorUnitary = (Micro.basis (SK.potential J) Γ).U := by
  change (hamiltonian_hermitian Γ J).eigenvectorUnitary =
    (Micro.hermitian (SK.potential J) Γ).eigenvectorUnitary
  exact (sameHermitianFrame_of_eq (hamiltonian_hermitian Γ J)
    (Micro.hermitian (SK.potential J) Γ) (standalone_hamiltonian_eq Γ J)).2

private theorem standalone_spinInEigenframe_eq (i : Fin n) :
    spinInEigenframe Γ J i = (Micro.basis (SK.potential J) Γ).entry (Micro.Z i) := by
  unfold spinInEigenframe WardSpectral.Frame.entry WardSpectral.Frame.change
  rw [standalone_eigenUnitary_eq, standalone_pauliZ_eq]

private theorem standalone_partition_eq :
    partition Γ β J = Micro.partition (Micro.basis (SK.potential J) Γ) β := by
  unfold partition Micro.partition
  simp only [standalone_energyLevel_eq]

private theorem standalone_gibbsPopulation_eq (a : SpinConfig n) :
    gibbsPopulation Γ β J a = Micro.pop (Micro.basis (SK.potential J) Γ) β a := by
  unfold gibbsPopulation Micro.pop
  rw [standalone_energyLevel_eq, standalone_partition_eq]

private theorem standalone_siteWeight_eq (i : Fin n) (k : SpinConfig n × SpinConfig n) :
    siteWeight Γ β J i k =
      Micro.wt (Micro.basis (SK.potential J) Γ)
        (Micro.pop (Micro.basis (SK.potential J) Γ) β) (Micro.Z i) k := by
  unfold siteWeight Micro.wt
  rw [standalone_gibbsPopulation_eq, standalone_spinInEigenframe_eq]

private theorem standalone_transitionWeight_eq (k : Fin n × SpinConfig n × SpinConfig n) :
    transitionWeight Γ β J k =
      Micro.weights (Micro.basis (SK.potential J) Γ)
        (Micro.pop (Micro.basis (SK.potential J) Γ) β) Micro.Z k := by
  unfold transitionWeight Micro.weights
  rw [standalone_siteWeight_eq]

private theorem standalone_transitionFrequency_eq (k : Fin n × SpinConfig n × SpinConfig n) :
    transitionFrequency Γ J k = |Micro.gap (Micro.basis (SK.potential J) Γ) k.2| := by
  unfold transitionFrequency Micro.gap
  rw [standalone_energyLevel_eq]

/-- Equality of the full atomic measures, including every degenerate and
zero-gap atom, before introducing the probability-measure wrapper. -/
theorem standalone_bondSpectrumMeasure_eq :
    bondSpectrumMeasure Γ β J = Micro.folded (SK.potential J) Γ β Micro.Z := by
  unfold bondSpectrumMeasure Micro.folded Micro.siteLaw Micro.mix WardSpectral.atoms
  simp only [standalone_transitionWeight_eq, standalone_transitionFrequency_eq]

theorem standalone_bondSpectrum_eq (hn : 0 < n) :
    bondSpectrum hn Γ β J = SK.bondSpectrum hn Γ β J := by
  apply ProbabilityMeasure.toMeasure_injective
  change bondSpectrumMeasure Γ β J = Micro.folded (SK.potential J) Γ β Micro.Z
  exact standalone_bondSpectrumMeasure_eq Γ β J

end FiniteSpectrumTransport

/-- Same thermodynamic limit in the same weak topology on the same disorder
space. This only transports convergence; it does not pass to a cold limit. -/
theorem nativeVolumeBridge : NativeVolumeBridge := by
  intro Γ β _ ν h
  apply (standalone_WeakInProb_iff (fun n : ℕ => bondLaw (n+1))
    (fun n => bondSpectrum (Nat.succ_pos n) Γ β) ν).2
  have hμ : (fun n : ℕ => bondLaw (n+1)) = (fun n => SK.bondLaw (n+1)) :=
    funext fun n => standalone_bondLaw_eq (n+1)
  have hs : (fun n : ℕ => bondSpectrum (Nat.succ_pos n) Γ β) =
      (fun n => SK.bondSpectrum (Nat.succ_pos n) Γ β) :=
    funext fun n => funext fun J => standalone_bondSpectrum_eq Γ β J (Nat.succ_pos n)
  rw [hμ, hs]
  exact h

end

end Paper1Palomar

/- Solution-side staging only; both adapter arguments are proof obligations.
   Do not select this conditional helper in Comparator. -/
namespace Paper1Palomar
open MeasureTheory Filter Topology
open scoped ENNReal Topology

theorem articleTarget_of_native
    (volumeMatch : NativeVolumeBridge)
    (phaseMatch : ∀ Γ β : ℝ, ∀ ν : SpectrumP,
      OriginalArticleStrongPhase Γ β ν → SK.OriginalArticleStrongPhase Γ β ν) :
    ArticleTarget := by
  obtain ⟨hlo, hhi, hright, hleft⟩ := SK.gap_ohmic_dichotomy
  refine ⟨nativeThreshold, hlo, hhi, ?_, ?_⟩
  · intro Γ hΓ
    obtain ⟨ν, hν⟩ := hright Γ hΓ
    exact ⟨ν, articleRightAt_of_native volumeMatch hν⟩
  · obtain ⟨η, hη, h⟩ := hleft
    refine ⟨η, hη, ?_⟩
    intro Γ hΓ hloΓ hhiΓ β hβ hβInf ν hν φ hφ v hv
    exact h Γ hΓ hloΓ hhiΓ β hβ hβInf ν (fun n => phaseMatch Γ (β n) (ν n) (hν n)) φ hφ v hv
end Paper1Palomar

public section

theorem SK.Palomar.gap_ohmic_dichotomy : Paper1Palomar.ArticleTarget :=
  Paper1Palomar.articleTarget_of_native Paper1Palomar.nativeVolumeBridge Paper1Palomar.phaseMatch

end
