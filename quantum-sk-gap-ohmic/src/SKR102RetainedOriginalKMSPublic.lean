module
public import SKCloneRetainedLimit
public import SKClonePhysicalWindowEntry
public import SKGridContact
public import SKOriginalLag
public import SKPairClosure

@[expose] public section
open MeasureTheory MeasureTheory.Measure Set Filter Topology Micro WardSpectral ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK
noncomputable section
variable {n : ℕ} {Γ β : ℝ}

abbrev R102RetainedGrid (β : ℝ) := CloneRetained × GridSpace β

def r102OriginalRaw {n : ℕ} {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) : Measure (ℕ→History n) :=
  cloneOriginalInfiniteKernel hΓ hβ 0 0 ∘ₘ disorder n

theorem r102_original_raw_eval (hΓ : 0≤Γ) (hβ : 0<β) (j : ℕ) :
    (r102OriginalRaw (n:=n) hΓ hβ).map (fun p=>p j)=annealed n Γ β := by
  ext A hA
  let κ : Kernel (Sample n) (ℕ→History n) := cloneOriginalInfiniteKernel hΓ hβ 0 0
  change ((κ ∘ₘ disorder n).map (fun p=>p j)) A = annealed n Γ β A
  rw [Measure.map_apply (measurable_pi_apply j) hA,
    Measure.bind_apply ((measurable_pi_apply j) hA) κ.aemeasurable,
    annealed]
  rw [Measure.bind_apply (f:=fun g : Sample n=>gibbsLoops (energy g) Γ β) hA
    (((joint_law hΓ hβ.le).comp energy_meas)).aemeasurable]
  apply lintegral_congr
  intro g
  have hp : ∀ _ : ℕ, IsProbabilityMeasure (clonePanelMarked Γ β 0 0 g) :=
    fun _=>clone_panel_marked_probability hΓ hβ 0 0 g
  change (cloneOriginalInfinite Γ β 0 0 g) ((fun p=>p j) ⁻¹' A) =
    gibbsLoops (energy g) Γ β A
  rw [← Measure.map_apply (measurable_pi_apply j) hA,cloneOriginalInfinite,
    @Measure.infinitePi_map_eval ℕ (fun _=>History n) _ (fun _=>clonePanelMarked Γ β 0 0 g) hp j,
    clone_marked_zero_exact hΓ hβ]

def r102RetainedGridMap (β : ℝ) (i : Fin n) (j : ℕ) (p : ℕ→History n) : R102RetainedGrid β :=
  (cloneRetainedActual β i p,observeGrid β (p j))

theorem r102_retained_grid_map_meas (β : ℝ) (i : Fin n) (j : ℕ) :
    Measurable (r102RetainedGridMap β i j) :=
  (clone_retained_actual_meas β i).prodMk ((observe_grid_meas β n).comp (measurable_pi_apply j))

def r102RetainedGridLaw (hΓ : 0≤Γ) (hβ : 0<β) (i : Fin n) (j : ℕ) :
    ProbabilityMeasure (R102RetainedGrid β) := by
  have : IsProbabilityMeasure (r102OriginalRaw (n:=n) hΓ hβ) := by
    unfold r102OriginalRaw
    infer_instance
  exact ⟨(r102OriginalRaw hΓ hβ).map (r102RetainedGridMap β i j),
    Measure.isProbabilityMeasure_map (r102_retained_grid_map_meas β i j).aemeasurable⟩

theorem r102_retained_pair_fst (hΓ : 0≤Γ) (hβ : 0<β) (i : Fin n) (j : ℕ) :
    (r102RetainedGridLaw hΓ hβ i j).map
      (continuous_fst.measurable.aemeasurable : AEMeasurable Prod.fst
        (r102RetainedGridLaw hΓ hβ i j : Measure (R102RetainedGrid β))) =
      cloneRetainedLaw hΓ hβ 0 0 i := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((r102OriginalRaw hΓ hβ).map (r102RetainedGridMap β i j)).map Prod.fst =
    (r102OriginalRaw hΓ hβ).map (cloneRetainedActual β i)
  rw [Measure.map_map measurable_fst (r102_retained_grid_map_meas β i j)]
  rfl

theorem r102_retained_pair_snd (hΓ : 0≤Γ) (hβ : 0<β) (i : Fin n) (j : ℕ) :
    (r102RetainedGridLaw hΓ hβ i j).map
      (continuous_snd.measurable.aemeasurable : AEMeasurable Prod.snd
        (r102RetainedGridLaw hΓ hβ i j : Measure (R102RetainedGrid β))) =
      gridLaw hΓ hβ n := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((r102OriginalRaw hΓ hβ).map (r102RetainedGridMap β i j)).map Prod.snd =
    (annealed n Γ β).map (observeGrid β)
  rw [Measure.map_map measurable_snd (r102_retained_grid_map_meas β i j)]
  change (r102OriginalRaw hΓ hβ).map
    (observeGrid β ∘ (fun p : ℕ→History n=>p j)) = (annealed n Γ β).map (observeGrid β)
  rw [← Measure.map_map (observe_grid_meas β n) (measurable_pi_apply j),
    r102_original_raw_eval hΓ hβ j]

/-- Extend any already fixed common strong retained limit by the actual
    unmarked grid observation of replica j. This does not replace its
    retained law by a new subsequence limit. -/
theorem r102_retained_grid_extend (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) (j : ℕ)
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ)) :
    ∃ (φ : ℕ→ℕ) (η : ProbabilityMeasure (R102RetainedGrid β)), StrictMono φ ∧
      Tendsto (fun k=>r102RetainedGridLaw hΓ hβ (i (φ k)) j) atTop (𝓝 η) ∧
      η.map (measurable_fst.aemeasurable : AEMeasurable Prod.fst (η : Measure (R102RetainedGrid β))) = ρ := by
  let μ := fun k=>r102RetainedGridLaw hΓ hβ (i k) j
  have ht : IsTightMeasureSet {((ν : ProbabilityMeasure (R102RetainedGrid β)) : Measure (R102RetainedGrid β)) |
      ν ∈ Set.range μ} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    let A := cloneMarkJumpCost Γ β 0 0
    obtain ⟨C,hC,hcut⟩ := clone_all_mark_bounds_compact hΓ hβ A hε
    refine ⟨C ×ˢ (Set.univ : Set (GridSpace β)),hC.prod isCompact_univ,?_⟩
    rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
    have he : (C ×ˢ (Set.univ : Set (GridSpace β)))ᶜ =
        (Prod.fst : R102RetainedGrid β→CloneRetained) ⁻¹' Cᶜ := by ext; simp
    rw [he,← Measure.map_apply measurable_fst hC.isClosed.measurableSet.compl]
    change ((μ m).map (measurable_fst.aemeasurable) : Measure CloneRetained) Cᶜ≤ε
    rw [r102_retained_pair_fst hΓ hβ (i m) j]
    exact hcut (N m) 0 0 (i m) le_rfl
  have hclosed : IsCompact (closure (Set.range μ)) := isCompact_closure_of_isTightMeasureSet ht
  obtain ⟨η,_,φ,hφ,h⟩ := hclosed.isSeqCompact (fun k : ℕ=>subset_closure (mem_range_self k))
  refine ⟨φ,η,hφ,h,?_⟩
  have f := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (continuous_fst : Continuous (Prod.fst : R102RetainedGrid β→CloneRetained))
  have ff := f.congr (fun k=>r102_retained_pair_fst hΓ hβ (i (φ k)) j)
  exact tendsto_nhds_unique ff (hρ.comp hφ.tendsto_atTop)

theorem r102_on_support {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) :
    ∀ᵐ x ∂μ, ∀ U,IsOpen U→x∈U→μ U≠0 := by
  have a : ∀ᵐ x ∂μ, ∀ U ∈ TopologicalSpace.countableBasis X, μ U=0→x∉U := by
    apply (ae_ball_iff (TopologicalSpace.countable_countableBasis _)).mpr
    intro U _
    by_cases e : μ U=0
    · exact (show ∀ᵐ x ∂μ, x∉U by simpa [ae_iff] using e).mono fun _ h _=>h
    exact Eventually.of_forall fun _ h=>False.elim (e h)
  filter_upwards [a] with x hx
  intro U ho hu e
  obtain ⟨V,v,h,l⟩ := (TopologicalSpace.isBasis_countableBasis _).exists_subset_of_mem_open hu ho
  exact hx V v (measure_mono_null l e) h

end
end SK
#print axioms SK.r102_original_raw_eval
#print axioms SK.r102_retained_pair_fst
#print axioms SK.r102_retained_pair_snd
#print axioms SK.r102_retained_grid_extend

open MeasureTheory MeasureTheory.Measure Set Filter Topology Micro WardSpectral ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK
noncomputable section
variable {n : ℕ} {Γ β : ℝ}

theorem r102_retained_grid_hilbert_agreement (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k)) (j : ℕ)
    {η : ProbabilityMeasure (R102RetainedGrid β)}
    (hη : Tendsto (fun k=>r102RetainedGridLaw hΓ hβ (i k) j) atTop (𝓝 η)) :
    ∀ᵐ x ∂(η : Measure (R102RetainedGrid β)),
      unitProfile Γ hβ x.2 =ᵐ[clock2] x.1.1 (j,j) := by
  let ν : ProbabilityMeasure (GridSpace β) := η.map
    (measurable_snd.aemeasurable : AEMeasurable Prod.snd (η : Measure (R102RetainedGrid β)))
  have hG : Tendsto (fun k=>gridLaw hΓ hβ (N k)) atTop (𝓝 ν) := by
    have b := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hη
      (continuous_snd : Continuous (Prod.snd : R102RetainedGrid β→GridSpace β))
    exact b.congr (fun k=>r102_retained_pair_snd hΓ hβ (i k) j)
  have G : GridLimit hΓ hβ ν := ⟨N,hN,hG⟩
  have q : QuasiMeasurePreserving (Prod.snd : R102RetainedGrid β→GridSpace β)
      (η : Measure (R102RetainedGrid β)) (ν : Measure (GridSpace β)) :=
    ⟨measurable_snd,Measure.AbsolutelyContinuous.rfl⟩
  filter_upwards [q.ae (grid_good G),r102_on_support (η : Measure (R102RetainedGrid β))] with x hx hsupport
  let D : Kern := (profile_mem hΓ hx).toLp _
  have rep : unitProfile Γ hβ x.2 =ᵐ[clock2] D := (profile_mem hΓ hx).coeFn_toLp.symm
  suffices eq : x.1.1 (j,j)=D by rw [eq];exact rep
  by_contra hne
  have p : 0<‖x.1.1 (j,j)-D‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let r := ‖x.1.1 (j,j)-D‖/20
  have hr : 0<r := by dsimp [r];positivity
  have hf := ((widthD_limit β).const_mul Γ).const_mul 8
  rw [mul_zero,mul_zero] at hf
  obtain ⟨m,hm⟩ := (hf.eventually (gt_mem_nhds hr)).exists
  let V : Set CloneRetained := {s | 9*r<‖s.1 (j,j)-D‖}
  let U : Set (R102RetainedGrid β) := V ×ˢ tubeGrid hβ x.2 m r
  have hV : IsOpen V := isOpen_lt continuous_const
    ((((continuous_apply (j,j)).comp continuous_fst).sub continuous_const).norm)
  have hU : IsOpen U := hV.prod (tubeGrid_open hβ x.2 m r)
  have xin : x∈U := by
    constructor
    · dsimp [V,r]
      linarith
    · exact Set.mem_iInter₂.mpr fun _ _=>by
        simp only [Set.mem_ofPred_eq,sub_self,abs_zero]
        exact hr
  let occ (k : ℕ) := excessive β m (N k) (Γ*widthD β m+r)
  have me (k : ℕ) : MeasurableSet (occ k) := MeasurableSet.iUnion (fun a : Cell m=>
    many_meas (N k) (measurableSet_Ioc (a:=lo β a) (b:=hi β a)) _)
  have b : Tendsto (fun k=>(annealed (N k) Γ β) (occ k)) atTop (𝓝 0) := by
    have t := ENNReal.tendsto_ofReal ((excessive_small hΓ hβ m hr).comp hN)
    rw [ENNReal.ofReal_zero] at t
    apply t.congr
    intro k
    have := annealed_prob hΓ hβ.le (N k)
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have bnd : ∀ᶠ k in atTop, (r102RetainedGridLaw hΓ hβ (i k) j : Measure (R102RetainedGrid β)) U ≤
      annealed (N k) Γ β (occ k) := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hk
    change ((r102OriginalRaw (n:=N k) hΓ hβ).map (r102RetainedGridMap β (i k) j)) U ≤ _
    rw [Measure.map_apply (r102_retained_grid_map_meas β (i k) j) hU.measurableSet]
    have eq := r102_original_raw_eval (n:=N k) hΓ hβ j
    have e : QuasiMeasurePreserving (fun p : ℕ→History (N k)=>p j)
        (r102OriginalRaw hΓ hβ) (annealed (N k) Γ β) :=
      ⟨measurable_pi_apply j,by rw [eq]⟩
    have hsub : (r102RetainedGridMap β (i k) j ⁻¹' U) ≤ᵐ[r102OriginalRaw hΓ hβ]
        ((fun p : ℕ→History (N k)=>p j) ⁻¹' occ k) := by
      filter_upwards [e.ae (annealed_valid hΓ hβ (N k))] with path hp
      intro inU
      by_contra bad
      have H := tube_ball hΓ hx rep hr hm hk (path j) hp inU.2 bad
      have H' : ‖D-Qblock β (path j)‖^2≤(9*r)^2 := by simpa only [onNet,Finset.mem_singleton,
        exists_eq_left,Set.mem_ofPred_eq] using H
      have t : 9*r<‖Qblock β (path j)-D‖ := inU.1
      rw [norm_sub_rev] at t
      nlinarith [mul_pos (sub_pos.mpr t)
        (show 0<‖D-Qblock β (path j)‖+9*r by positivity)]
    refine (measure_mono_ae hsub).trans_eq ?_
    rw [← Measure.map_apply (measurable_pi_apply j) (me k),eq]
  have wz : Tendsto (fun k=>(r102RetainedGridLaw hΓ hβ (i k) j : Measure (R102RetainedGrid β)) U)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
      (Eventually.of_forall fun _=>bot_le) bnd
  have zz : (η : Measure (R102RetainedGrid β)) U=0 :=
    nonpos_iff_eq_zero.mp
      ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hη hU).trans_eq wz.liminf_eq)
  exact hsupport U hU xin zz

/-- Each diagonal coordinate of the given common retained unmarked
limit can be realized by the original a.s. folded physical KMS profile,
on a coupled law with the exact original retained marginal. -/
theorem r102_retained_original_kms (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k)) (j : ℕ)
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ)) :
    ∃ (η : ProbabilityMeasure (R102RetainedGrid β)) (f : GridSpace β→SpectrumP),
      η.map (measurable_fst.aemeasurable : AEMeasurable Prod.fst (η : Measure (R102RetainedGrid β))) = ρ ∧
      Measurable (fun z => (f z : Measure ℝ)) ∧
      ∀ᵐ x ∂(η : Measure (R102RetainedGrid β)),
        unitProfile Γ hβ x.2 =ᵐ[clock2] x.1.1 (j,j) ∧
        FoldedLaw β (profile Γ hβ x.2) (f x.2 : Measure ℝ) ∧
        contactValue β (physicalF Γ β) 0 (x.1.1 (j,j)) = envelope β (physicalF Γ β) 0 := by
  obtain ⟨φ,η,hφ,hη,e⟩ := r102_retained_grid_extend hΓ hβ N i j hρ
  let ν : ProbabilityMeasure (GridSpace β) := η.map
    (measurable_snd.aemeasurable : AEMeasurable Prod.snd (η : Measure (R102RetainedGrid β)))
  have hG : Tendsto (fun k=>gridLaw hΓ hβ (N (φ k))) atTop (𝓝 ν) := by
    have b := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hη
      (continuous_snd : Continuous (Prod.snd : R102RetainedGrid β→GridSpace β))
    exact b.congr (fun k=>r102_retained_pair_snd hΓ hβ (i (φ k)) j)
  have G : GridLimit hΓ hβ ν := ⟨N ∘ φ,hN.comp hφ.tendsto_atTop,hG⟩
  have q : QuasiMeasurePreserving (Prod.snd : R102RetainedGrid β→GridSpace β)
      (η : Measure (R102RetainedGrid β)) (ν : Measure (GridSpace β)) :=
    ⟨measurable_snd,Measure.AbsolutelyContinuous.rfl⟩
  obtain ⟨f,hf,hfold⟩ := measurable_random_law G
  refine ⟨η,f,e,hf,?_⟩
  filter_upwards [r102_retained_grid_hilbert_agreement hΓ hβ (N ∘ φ)
      (hN.comp hφ.tendsto_atTop) (fun k=>i (φ k)) j hη,
    q.ae hfold,q.ae (grid_contact (physicalF_exact hΓ hβ) G)] with x hr hfo hd
  obtain ⟨D,hD,hc,_⟩ := hd
  have eq : x.1.1 (j,j)=D := Lp.ext (hr.symm.trans hD)
  exact ⟨hr,hfo,by simpa only [eq] using hc⟩

end
end SK
end
#print axioms SK.r102_retained_grid_hilbert_agreement
#print axioms SK.r102_retained_original_kms
