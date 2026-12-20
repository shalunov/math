module

public import Next17
public import SKR102FiniteSlabPartitionIdentity
public import SKR102ExactPositiveComplementModes
public import SKR102OriginalSlabOccupationReindex
public import SKSlabMeasure18

@[expose] public section



-- Source unit: SKR102Next17AnchoredPartition.lean

noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology ENNReal RealInnerProductSpace lp Classical BigOperators
namespace SK
open PhysicalRenewal.Mehl
open Next17

private theorem next17_free_factor_pos {n m : ℕ} {Γ β : ℝ} (hb : 0<β)
    (w : Fin (m+1)→ℝ) (hw : ∀ i,0<w i) : 0<freeFactor n Γ β w := by
  unfold freeFactor
  refine mul_pos (partition_pos (basis (0 : Cube n→ℝ) Γ) β) (Finset.prod_pos fun j _=>?_ )
  exact inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    nlinarith only [mul_pos hb (hw j.2)])))

/-- Pass17 gives the nonnegative two-eigenframe expansion. Change to the
actual common occupation-basis ordered trace with the existing exact
trace lemma; there is no new trace/spectral construction. -/
private theorem next17_ordered_of_mixed_hassum {n m : ℕ} {β b Z : ℝ}
    (s : R102OriginalSlabFrames n (Mode n m) β b)
    (hb : 0<β) (h : b∈Icc (0:ℝ) 1)
    (hs : HasSum (mixedWeight β (β*b) s.left s.right s.eLeft s.eRight) Z) :
    s.orderedTrace hb h=Z := by
  let t := (r102_slab_clock_normalization hb h).1
  let A := realSpectralHeat s.left s.eLeft s.boundLeft t.1
  let B := realSpectralHeat s.right s.eRight s.boundRight (sub_nonneg.mpr t.2)
  let c := r102CommonSpinOccupationBasis (n:=n) (J:=Mode n m)
  have ha : hsMass s.left A≠⊤ := by
    unfold A
    rw [realSpectralHeat_basis_mass,
      ←ENNReal.ofReal_tsum_of_nonneg (fun _=>(Real.exp_pos _).le) s.doubleLeft]
    exact ENNReal.ofReal_ne_top
  have hd : hsMass s.left B≠⊤ := by
    unfold B
    rw [actual_hsMass_basis_irrel s.left s.right,realSpectralHeat_basis_mass,
      ←ENNReal.ofReal_tsum_of_nonneg (fun _=>(Real.exp_pos _).le) s.doubleRight]
    exact ENNReal.ofReal_ne_top
  change (∑' i,inner ℝ (c i) (A (B (c i))))=Z
  rw [←actual_hs_product_trace_basis_irrel s.left c A B ha hd]
  calc
    _ = ∑' i,∑' j,mixedWeight β (β*b) s.left s.right s.eLeft s.eRight (i,j) := by
      refine tsum_congr fun i=>?_
      have ai (v : Space n m) :
          inner ℝ (s.left i) (A v)=Real.exp (-(β*b)*s.eLeft i)*inner ℝ (s.left i) v := by
        simpa only [HilbertBasis.repr_apply_apply] using
          realSpectralHeat_repr s.left s.eLeft s.boundLeft t.1 v i
      rw [ai,r102_slab_spectral_quad s.right s.eRight s.boundRight (sub_nonneg.mpr t.2)]
      rw [← (r102_slab_spectral_quad_summable s.right s.eRight s.boundRight
        (sub_nonneg.mpr t.2) (s.left i)).tsum_mul_left]
      exact tsum_congr (fun j=>by simp only [mixedWeight,mul_assoc])
    _ = Z := hs.summable.tsum_prod.symm.trans hs.tsum_eq

/-- Exact spectral trace data only on the anchored interval needed by
generic marked selection. This deliberately does not require translation
of the mark to other cuts of the circle. -/
def R102OriginalAnchoredSpectralTraceInput : Prop :=
  ∀ (n m : ℕ), 0<n → ∀ (Γ β : ℝ), 0<Γ → ∀ hb : 0<β,
    ∀ (g : Sample n) (a w : Fin (m+1)→ℝ), (∀ j,0<a j) → (∀ j,0<w j) →
    ∀ b ε : ℝ,0<b → b<1 →
    let x := 1+ε*(1-b)
    let y := 1+ε*(0-b)
    let B := ∑ j : Fin m,a j.succ • probeMark hb (w j.succ)
    let C := freeFactor n Γ β w
    let M := B+r102OscModMark hb (a 0) (w 0) ε (r102IntervalModulation 0 b)
      (r102_interval_modulation_tame 0 b)
    ∃ (v₀ v₁ : Frame17 n m) (e₀ e₁ : Index n m→ℝ),
      spectral Γ β g a w x v₀ e₀ ∧ spectral Γ β g a w y v₁ e₁ ∧
      (∑' i,Real.exp (-β*e₀ i))=C*volumeZ Γ β 1 0 (B+(a 0*x^2) • probeMark hb (w 0)) g ∧
      (∑' i,Real.exp (-β*e₁ i))=C*volumeZ Γ β 1 0 (B+(a 0*y^2) • probeMark hb (w 0)) g ∧
      HasSum (mixedWeight β (β*b) v₀ v₁ e₀ e₁) (C*volumeZ Γ β 1 0 M g)

/-- Restriction from the exact published Pass17 interface. The two-pin
profile of its supplied mark is exactly the existing native L² mark. -/
theorem r102_next17_to_anchored_spectral_trace
    (finite : Next17.finiteSlabGoal) : R102OriginalAnchoredSpectralTraceInput := by
  intro n m hn Γ β hg hb g a w ha hw b ε hb0 hb1
  let K : Kern := ∑ j : Fin m,a j.succ • probeMark hb (w j.succ)
  let C := freeFactor n Γ β w
  let o := r102OscModMark hb (a 0) (w 0) ε (r102IntervalModulation 0 b)
    (r102_interval_modulation_tame 0 b)
  obtain ⟨M,v₀,v₁,e₀,e₁,hM,hS₀,hS₁,hZ₀,hZ₁,hZ⟩ :=
    finite n m hn Γ β hg hb g a w ha hw 0 b ε le_rfl hb0 hb1.le (by simpa using hb1)
  have em : M=K+o := by
    apply Lp.ext
    filter_upwards [hM,ae_clock,Lp.coeFn_add K o,
      r102_original_modulated_probe_mark_ae hb (ha 0) (hw 0) ε
        (r102IntervalModulation 0 b) (r102_interval_modulation_tame 0 b)] with v hv hvC hAdd hO
    rw [hAdd,hv]
    simp only [Pi.add_apply]
    rw [show o v=_ from hO,r102RawModulatedProbe]
    have e := r102_physical_probe_pair_point hb (ha 0) (hw 0) v
      (time_gap (clock_duration hb hvC.1) (clock_duration hb hvC.2))
    rw [e]
    have c (x : ℝ) :
      (if x∈Ioc (0:ℝ) b then 1+ε*(1-(b-0)) else 1+ε*(0-(b-0))) =
      1+ε*r102IntervalModulation 0 b x := by
      by_cases hx : x∈Ioc (0:ℝ) b <;> simp [r102IntervalModulation,hx]
    rw [c,c]
  refine ⟨v₀,v₁,e₀,e₁,?_,?_,?_,?_,?_⟩
  · simpa only [sub_zero] using hS₀
  · simpa only [sub_zero] using hS₁
  · simpa only [sub_zero] using hZ₀
  · simpa only [sub_zero] using hZ₁
  · change HasSum (mixedWeight β (β*b) v₀ v₁ e₀ e₁)
      (C*volumeZ Γ β 1 0 (K+o) g)
    rw [←em]
    simpa only [sub_zero] using hZ

/-- Same-disorder, anchored physical three-partition certificate. -/
theorem r102_anchored_finite_partition_identity
    (finite : R102OriginalAnchoredSpectralTraceInput) {n m : ℕ} (hn : 0<n)
    {Γ β b : ℝ} (hg : 0<Γ) (hb : 0<β) (h : b∈Ioo (0:ℝ) 1)
    (g : Sample n) (a w : Fin (m+1)→ℝ) (ha : ∀ j,0<a j) (hw : ∀ j,0<w j)
    (ε : ℝ) :
    ∃ s : R102OriginalSlabFrames n (Mode n m) β b,
      R102OriginalFiniteSlabPartitionIdentity (Γ:=Γ) hb ⟨h.1.le,h.2.le⟩
        (∑ j : Fin m,a j.succ • probeMark hb (w j.succ)) (a 0) (w 0) ε g s := by
  let C := freeFactor n Γ β w
  obtain ⟨v₀,v₁,e₀,e₁,hS₀,hS₁,hZ₀,hZ₁,hZ⟩ :=
    finite n m hn Γ β hg hb g a w ha hw b ε h.1 h.2
  obtain ⟨⟨L₀,hL₀⟩,hSum0,_⟩ := hS₀
  obtain ⟨⟨L₁,hL₁⟩,hSum1,_⟩ := hS₁
  have posC : 0<C := next17_free_factor_pos hb w hw
  have pos (E : Index n m→ℝ) (T : Kern)
      (hX : ∑' i,Real.exp (-β*E i)=C*volumeZ Γ β 1 0 T g) :
      0<∑' i,r102SlabEigenWeight E β i := by
    change 0<∑' i,Real.exp (-β*E i)
    rw [hX]
    exact mul_pos posC (volume_pos hg.le hb 1 0 T g)
  let s : R102OriginalSlabFrames n (Mode n m) β b :=
    ⟨v₀,v₁,e₀,e₁,-L₀,-L₁,fun i=>by simpa using hL₀ i,fun i=>by simpa using hL₁ i,
      hSum0 β hb,hSum1 β hb,pos _ _ hZ₀,pos _ _ hZ₁,
      hSum0 _ (by have q := mul_pos hb h.1; linarith),
      hSum1 _ (by have q : β*b<β := (mul_lt_mul_of_pos_left h.2 hb).trans_eq (mul_one _); linarith)⟩
  refine ⟨s,C,posC,?_,?_,?_⟩
  · exact next17_ordered_of_mixed_hassum s hb ⟨h.1.le,h.2.le⟩ hZ
  · have fac : r102SlabCouplingFactor b ε 0=1+ε*(1-b) := by simp [r102SlabCouplingFactor]
    change (∑' j,Real.exp (-β*e₀ j))=C*volumeZ Γ β 1 0
      (r102SlabStaticMark hb (∑ j : Fin m,a j.succ • probeMark hb (w j.succ)) (a 0) (w 0) b ε 0) g
    rw [r102SlabStaticMark,fac]
    exact hZ₀
  · have fac : r102SlabCouplingFactor b ε 1=1+ε*(0-b) := by
      norm_num [r102SlabCouplingFactor]
    change (∑' j,Real.exp (-β*e₁ j))=C*volumeZ Γ β 1 0
      (r102SlabStaticMark hb (∑ j : Fin m,a j.succ • probeMark hb (w j.succ)) (a 0) (w 0) b ε 1) g
    rw [r102SlabStaticMark,fac]
    exact hZ₁

#print axioms r102_next17_to_anchored_spectral_trace
#print axioms r102_anchored_finite_partition_identity
end SK

-- Source unit: SKR102Pass18ToGenericRetainedPhase.lean

noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology BigOperators Classical
namespace SK

/-- Literal prior partition input for the dense positive finite cutoff
family. Pass17's physical labels use Fin and the existing binder uses
Unit only as an occupation coordinate presentation; no model changes. -/
theorem r102_anchored_generic_partition_input
    (p : R102OriginalAnchoredSpectralTraceInput) {Γ β α : ℝ} {K : Kern} (hg : 0<Γ) (hb : 0<β)
    {U : Type*} [Fintype U] (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α)
    (A W : U→ℝ) (hA : ∀ u,0<A u) (hW : ∀ u,0<W u)
    (k : K=∑ u,A u • probeMark hb (W u)) :
    R102OriginalGenericFinitePartitionInput (fun _=>Unit) f := by
  intro i b h
  apply Eventually.of_forall
  intro ε
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply Eventually.of_forall
  intro m
  apply ae_of_all
  intro g
  let I := R102GenericAuxMode U i m
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let astr := r102GenericAuxStrength f A i m
  let ws := r102GenericAuxFrequency f W i m
  let a : Fin (d+1)→ℝ := Fin.cases (f.strength i) (astr ∘ e)
  let w : Fin (d+1)→ℝ := Fin.cases (f.freq i) (ws ∘ e)
  have hh := r102_generic_aux_mode_positive f A W hA hW i m
  have apos : ∀ j,0<a j := by
    intro j
    refine Fin.cases (f.str_pos i) (fun j=>?_ ) j
    exact hh.1 (e j)
  have wpos : ∀ j,0<w j := by
    intro j
    refine Fin.cases (f.freq_pos i) (fun j=>?_ ) j
    exact hh.2 (e j)
  have qb : (∑ j : Fin d,a j.succ • probeMark hb (w j.succ))=f.finiteOther i m := by
    change (∑ j : Fin d,astr (e j) • probeMark hb (ws (e j)))=_
    rw [e.sum_comp (fun j=>astr j • probeMark hb (ws j))]
    exact (r102_generic_finite_other_eq_positive_aux_sum f A W k i m).symm
  obtain ⟨s,ss⟩ := r102_anchored_finite_partition_identity p hn hg hb h g a w apos wpos ε
  have hs : R102OriginalFiniteSlabPartitionIdentity (Γ:=Γ) hb ⟨h.1.le,h.2.le⟩
      (f.finiteOther i m) (f.strength i) (f.freq i) ε g s := by
    rwa [qb] at ss
  have : Nonempty (Next17.Mode n d) := ⟨(⟨0,hn⟩,0)⟩
  let e' := r102_original_finite_bath_occupation_equiv_unit n (Next17.Mode n d)
  exact ⟨s.reindexOccupation e',r102_original_slab_partition_identity_reindex hb
    ⟨h.1.le,h.2.le⟩ (f.finiteOther i m) (f.strength i) (f.freq i) ε g s e' hs⟩

/-- Actual original retained marked diagonal at one fixed positive
probe strength. The selected optimizer, uncorrected marked Gibbs tube
and corrected mean limits are the exact outputs of the checked native
receiver. No marked joint replica support point is asserted. -/
theorem r102_anchored_fixed_positive_mark_phase
    (p : R102OriginalAnchoredSpectralTraceInput) {Γ β u w α : ℝ} (hg : 0<Γ) (hb : 0<β)
    (hu : 0<u) (hw : 0<w) (hα : 0<α) :
    ∃ L,PositiveHarmonics hb α L ∧
      R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb (u • probeMark hb w+L) := by
  let K := u • probeMark hb w
  obtain ⟨f,xf⟩ := r102_original_fixed_generic_selection_of_finite_partition_identity
    hg.le hb K hα (fun _=>Unit)
  have hK : K=∑ j : Unit,(fun _ : Unit=>u) j • probeMark hb ((fun _ : Unit=>w) j) := by
    simp [K]
  refine ⟨f.L,⟨f.norm_lt,f.freq,f.strength,fun j=>⟨f.freq_pos j,f.str_pos j⟩,
    f.sum_str,f.total_lt,f.mode_sum⟩,?_⟩
  exact xf (r102_anchored_generic_partition_input p hg hb f
    (fun _ : Unit=>u) (fun _ : Unit=>w) (fun _=>hu) (fun _=>hw) hK)

/-- Exact Pass17 entry point; the receiver also accepts the strictly
smaller anchored data directly. -/
theorem r102_next17_fixed_positive_mark_phase
    (p : Next17.finiteSlabGoal) {Γ β u w α : ℝ} (hg : 0<Γ) (hb : 0<β)
    (hu : 0<u) (hw : 0<w) (hα : 0<α) :
    ∃ L,PositiveHarmonics hb α L ∧
      R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb (u • probeMark hb w+L) :=
  r102_anchored_fixed_positive_mark_phase (r102_next17_to_anchored_spectral_trace p) hg hb hu hw hα

/-- Exact Pass18 entry point. The scientific input remains the named
original three scalar mass identifications, not a new pressure axiom. -/
theorem r102_pass18_fixed_positive_mark_phase
    (p : Slab18.physicalMassGoal) {Γ β u w α : ℝ} (hg : 0<Γ) (hb : 0<β)
    (hu : 0<u) (hw : 0<w) (hα : 0<α) :
    ∃ L,PositiveHarmonics hb α L ∧
      R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb (u • probeMark hb w+L) :=
  r102_next17_fixed_positive_mark_phase (Slab18.reduce_original p) hg hb hu hw hα

#print axioms r102_anchored_generic_partition_input
#print axioms r102_anchored_fixed_positive_mark_phase
#print axioms r102_pass18_fixed_positive_mark_phase
end SK
