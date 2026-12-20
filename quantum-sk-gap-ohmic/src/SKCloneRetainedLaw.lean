module
public import SKCloneTotalActivity
public import SKClonePhysicalCompact

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

instance cloneKernMeasurableSpace : MeasurableSpace Kern := borel Kern
instance cloneKernBorelSpace : BorelSpace Kern := ⟨rfl⟩

instance cloneKernSecondCountable : SecondCountableTopology Kern := by
  have h₁ : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
  have h₂ : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩
  exact Lp.SecondCountableTopology

abbrev CloneMomentKey := (d : ℕ) × (Fin d→ℕ)
abbrev CloneRetained := ((ℕ×ℕ)→Kern) × (CloneMomentKey→(↥Band×↥Band))

theorem clone_panel_full_meas {n : ℕ} {R : Type*} (β : ℝ) (i j : R) :
    Measurable (fun p : R→History n=>Rblock β (p i) (p j)) := by
  apply measurable_of_isOpen
  intro V hV
  let rad (v : V) : ℝ := Classical.choose (Metric.isOpen_iff.mp hV v v.2)
  have hr (v : V) : 0<rad v ∧ Metric.ball (v:Kern) (rad v) ⊆ V :=
    Classical.choose_spec (Metric.isOpen_iff.mp hV v v.2)
  have hU : (⋃ v : V,Metric.ball (v:Kern) (rad v))=V := by
    apply Subset.antisymm (Set.iUnion_subset fun v=>(hr v).2)
    intro v hv
    exact Set.mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball_self (hr ⟨v,hv⟩).1⟩
  obtain ⟨T,hT,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun v : V=>Metric.ball (v:Kern) (rad v)) (fun _=>Metric.isOpen_ball)
  rw [← hU,← hcover,Set.preimage_iUnion₂]
  apply MeasurableSet.biUnion hT
  intro v _
  have hEq : (fun p : R→History n=>Rblock β (p i) (p j)) ⁻¹'
      Metric.ball (v:Kern) (rad v) =
      {p | ‖Rblock β (p i) (p j)-(v:Kern)‖<rad v} := by
    ext p
    change dist (Rblock β (p i) (p j)) (v:Kern)<rad v ↔ _
    rw [dist_eq_norm]
    rfl
  rw [hEq]
  exact measurableSet_lt (clone_cross_block_ball_meas β i j v.val) measurable_const

theorem clone_empirical_moment_cap {n : ℕ} (hn : 0<n) {R ι : Type*} [Fintype ι]
    (β : ℝ) (r : ι→R) (p : R→History n) :
    |clone_original_actual_empirical_moment β r p|≤1 := by
  unfold clone_original_actual_empirical_moment
  rw [abs_div,Nat.abs_cast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  rw [one_mul]
  calc
    |∑ i,cloneOriginalSiteMoment β r p i| ≤ ∑ i,|cloneOriginalSiteMoment β r p i| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n,(1:ℝ) := Finset.sum_le_sum fun i _=>clone_original_site_moment_cap β r i p
    _ = n := by simp

theorem clone_empirical_moment_meas {n : ℕ} {R ι : Type*} [Fintype ι]
    (β : ℝ) (r : ι→R) :
    Measurable (fun p : R→History n=>clone_original_actual_empirical_moment β r p) := by
  unfold clone_original_actual_empirical_moment
  exact (Finset.measurable_fun_sum _ (fun i _=>clone_original_site_moment_meas β r i)).div_const _

/-- Every finite ordered clone tuple and monomial is retained at
    once: repeated arguments encode powers of the temporal mean.
    Coordinate 1 is the actual last site, 2 the same-array average. -/
def cloneRetainedActual {n : ℕ} (β : ℝ) (i : Fin n) (p : ℕ→History n) : CloneRetained :=
  (clone_original_full_overlap_panel β p,fun k=>
    (⟨cloneOriginalSiteMoment β k.2 p i,abs_le.mp (clone_original_site_moment_cap β k.2 i p)⟩,
     ⟨clone_original_actual_empirical_moment β k.2 p,
       abs_le.mp (clone_empirical_moment_cap (Fin.pos i) β k.2 p)⟩))

theorem clone_retained_actual_meas {n : ℕ} (β : ℝ) (i : Fin n) :
    Measurable (cloneRetainedActual β i) := by
  have h : Measurable (clone_original_full_overlap_panel (R:=ℕ) (n:=n) β) :=
    Measurable.of_eval (fun ij : ℕ×ℕ=>clone_panel_full_meas β ij.1 ij.2)
  apply h.prodMk
  apply Measurable.of_eval
  intro k
  exact (clone_original_site_moment_meas β k.2 i).subtype_mk.prodMk
    (clone_empirical_moment_meas β k.2).subtype_mk

def cloneRetainedLaw {n : ℕ} {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern)
    (i : Fin n) : ProbabilityMeasure CloneRetained :=
  ⟨(cloneOriginalInfiniteKernel hΓ hβ a K ∘ₘ disorder n).map (cloneRetainedActual β i),
    ((Measure.isProbabilityMeasure_map_iff (clone_retained_actual_meas β i).aemeasurable).2 inferInstance)⟩

def cloneRetainedCompact (β : ℝ) (B : ℕ→ℝ) : Set CloneRetained :=
  (Set.univ.pi (fun ij : ℕ×ℕ=>cloneCompactBlocks β (B ij.1+B ij.2))) ×ˢ Set.univ

theorem clone_retained_compact {β : ℝ} (hβ : 0<β) (B : ℕ→ℝ) (hB : ∀ i,0≤B i) :
    IsCompact (cloneRetainedCompact β B) := by
  have h1 : IsCompact (Set.univ.pi (fun ij : ℕ×ℕ=>cloneCompactBlocks β (B ij.1+B ij.2))) :=
    isCompact_univ_pi fun ij : ℕ×ℕ=>clone_compact_blocks hβ (add_nonneg (hB ij.1) (hB ij.2))
  have hB1 : CompactSpace (↥Band) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hB2 : CompactSpace ((↥Band)×(↥Band)) := inferInstance
  have hu : IsCompact (Set.univ : Set (CloneMomentKey→(↥Band×↥Band))) := isCompact_univ
  exact h1.prod hu

theorem clone_retained_of_count_good {n : ℕ} (β : ℝ) (B : ℕ→ℝ)
    (i : Fin n) (p : ℕ→History n)
    (hp : ∀ j,valid β 0 (p j).count (p j).tape)
    (hB : ∀ j,p j∉cloneCountBad n (B j)) :
    cloneRetainedActual β i p ∈ cloneRetainedCompact β B := by
  refine ⟨?_,Set.mem_univ _⟩
  intro j _
  apply subset_closure
  have hn : 0<(n:ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  refine ⟨n,p j.1,p j.2,Fin.pos i,hp j.1,hp j.2,(div_le_iff₀ hn).mpr ?_,rfl⟩
  have h₁ : ((p j.1).count:ℝ)≤(n:ℝ)*B j.1 := le_of_not_gt (hB j.1)
  have h₂ : ((p j.2).count:ℝ)≤(n:ℝ)*B j.2 := le_of_not_gt (hB j.2)
  nlinarith only [h₁,h₂]

end SK
end
end
#print axioms SK.clone_retained_actual_meas
#print axioms SK.clone_retained_of_count_good
#print axioms SK.cloneRetainedLaw
