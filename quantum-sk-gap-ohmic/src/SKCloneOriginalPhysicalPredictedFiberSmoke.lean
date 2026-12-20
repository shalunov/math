module
public import SKCloneConditionalSuffixGrid
public import SKCloneGroupedMappedNativeSmoke
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Layercake
public import SKCloneGroupPhysicalApproximationSmoke

/- BEGIN EXACT SOURCE SKCloneOriginalPhysicalPressureNativeSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalJointSplitNativeSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneJointKernelSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneUniformRockafellarTail.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Classical
namespace SK

variable {α : Measure ↥Band} [IsProbabilityMeasure α] {β s : ℝ}

/-- Unlike pointwise use of moving_close, the cutoff choice is
uniform over all normalized unit-slope terminals at once.
This is what allows convergence for every bounded spin test
on a single physical conditional law. -/
theorem clone_moving_close_all_unit {t : ℕ→ℝ} (e : Tendsto t atTop (𝓝 s))
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop,∀ (F : ℝ→ℝ) (C : ℝ),controlledLog C F→unitSlope F→
      ∀ x,|movingValue β α F (t n) x-movingValue β α F s x|<ε := by
  have z : Tendsto (fun n=>flowScale β (t n)) atTop (𝓝 (flowScale β s)) :=
    ((e.const_sub 1).const_mul _).sqrt
  by_cases p : s<1
  · obtain ⟨B,b⟩ := z.abs.bddAbove_range
    obtain ⟨k,u⟩ := ((modulus_vanish B).eventually (gt_mem_nhds (by positivity : 0<ε/3))).exists
    have a (n : ℕ) : |flowScale β (t n)|≤B := b ⟨n,rfl⟩
    have c {y : ℝ} (v : |flowScale β y|≤B) : 2*heatModulus (width (flowScale β y) k)<ε/3 := by
      apply lt_of_le_of_lt _ u
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply modulus_le
      rw [width,abs_div,abs_div]
      exact div_le_div_of_nonneg_right (v.trans (le_abs_self _)) (abs_nonneg _)
    have l := (z.div_const (Real.sqrt ((k:ℝ)+1))).pow 2
    have v := ((l.sub_const ((width (flowScale β s) k)^2)).abs).sqrt
    change Tendsto (fun n=>Real.sqrt |width (flowScale β (t n)) k^2-width (flowScale β s) k^2|)
      atTop (𝓝 (Real.sqrt |width (flowScale β s) k^2-width (flowScale β s) k^2|)) at v
    rw [sub_self,abs_zero,Real.sqrt_zero] at v
    have m := (modulus_null v).const_mul (↑(k+1:ℕ):ℝ)
    rw [mul_zero] at m
    have o := (e.sub_const s).abs
    rw [sub_self,abs_zero] at o
    have y : (0:ℝ)<(1-s)/((k:ℝ)+1) := div_pos (by linarith) (by positivity)
    have e' := ((e.const_sub 1).div_const ((k:ℝ)+1)).sub o
    rw [sub_zero] at e'
    filter_upwards [e.eventually (gt_mem_nhds p),o.eventually (gt_mem_nhds y),
      e'.eventually (lt_mem_nhds y),m.eventually (gt_mem_nhds (by positivity : 0<ε/3))]
      with n hn hn' hn'' hm F C h j x
    have g := time_one_side (α:=α) h j β k hn p hn' x
    have f := time_one_side (α:=α) h j β k p hn (by rw [abs_sub_comm]; exact sub_pos.mp hn'') x
    rw [abs_sub_comm (width _ _ ^ 2)] at f
    rw [abs_lt]
    constructor <;> linarith only [c (a n),c (le_of_tendsto z.abs (Eventually.of_forall a)),hm,g,f]
  have u : flowScale β s=0 := Real.sqrt_eq_zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
  rw [u] at z
  filter_upwards [(modulus_null z).eventually (gt_mem_nhds he)] with n hn F C h j x
  have m := moving_end (α:=α) h j β s x
  rw [u,heatModulus,step_zero,abs_zero,abs_nonpos_iff,sub_eq_zero] at m
  rw [m]
  exact (moving_end (α:=α) h j β _ _).trans_lt hn

/-- Uniform in the terminal as well as the real initial bias:
the simultaneous cutoff is fixed before a spin test is chosen. -/
theorem clone_uniform_rescaled_suffix_all_unit
    {t : ℕ→ℝ} {k : ℕ→ℕ} (ht : Tendsto t atTop (𝓝 s)) (hk : Tendsto k atTop atTop)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop,∀ (F : ℝ→ℝ) (C : ℝ),controlledLog C F→unitSlope F→
      ∀ x,|cloneRescaledSuffixGrid β α F (t n) (k n) x-movingValue β α F s x|<ε := by
  have hf : Tendsto (fun n=>flowScale β (t n)) atTop (𝓝 (flowScale β s)) :=
    ((ht.const_sub 1).const_mul _).sqrt
  obtain ⟨B,hB⟩ := hf.abs.bddAbove_range
  have hW (n : ℕ) : width (flowScale β (t n)) (k n)≤|width B (k n)| := by
    unfold width
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
      ((le_abs_self _).trans ((hB ⟨n,rfl⟩).trans (le_abs_self _))) (Real.sqrt_nonneg _)
  have he' := ((cell_vanish B).comp hk).abs
  change Tendsto (fun n=>|width B (k n)|) atTop (𝓝 |(0:ℝ)|) at he'
  rw [abs_zero] at he'
  have hz : Tendsto (fun n=>width (flowScale β (t n)) (k n)) atTop (𝓝 0) :=
    squeeze_zero (fun n=>by unfold flowScale width; positivity) hW he'
  have hM := (modulus_null hz).const_mul 2
  rw [mul_zero] at hM
  filter_upwards [hM.eventually_lt_const (half_pos he),
    clone_moving_close_all_unit (β:=β) (α:=α) ht (half_pos he)] with n hn ht' F C hF hS x
  have h := continuum_bounds hF hS (flowScale β (t n)) (rescaledLaw (t n) α) x (k n)
  change movingValue β α F (t n) x≤cloneRescaledSuffixGrid β α F (t n) (k n) x ∧
    cloneRescaledSuffixGrid β α F (t n) (k n) x≤movingValue β α F (t n) x+
      2*heatModulus (width (flowScale β (t n)) (k n)) at h
  have G := abs_lt.mp (ht' F C hF hS x)
  rw [abs_lt]
  constructor <;> linarith only [h.1,h.2,G.1,G.2,hn,he]

end SK
end
end
#print axioms SK.clone_moving_close_all_unit
#print axioms SK.clone_uniform_rescaled_suffix_all_unit

/- END EXACT SOURCE SKCloneUniformRockafellarTail.lean -/

/- BEGIN EXACT SOURCE SKCloneActualSuffixKernelFinite.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Classical
namespace SK

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℝ→ℝ} {C M₀ β s : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- Literal normalized Pass12 transition recursion with an
arbitrary initial bias, followed by the physical spin kernel.
The resulting family is a measurable Markov kernel. -/
def cloneSpinSuffixKernel (hF : controlledLog C F) (K : Kernel ℝ Ω) :
    (l : ℕ) → (w : ℕ→ℝ) → (hw : ∀ j,0≤w j) → (r : ℝ) → Kernel ℝ Ω
  | 0, _, _, _ => K
  | l+1, w, hw, r =>
    let G := heatTower (shiftSeq w) (fun _=>r) l F
    let hG := Classical.choose_spec (heat_tree_control (w:=shiftSeq w) l (fun _=>r)
      hF (fun j=>hw (j+1)))
    let L : Kernel ℝ ℝ := ⟨spatialLaw G (w 0) r,spatial_meas hG (hw 0) r⟩
    (cloneSpinSuffixKernel hF K l (shiftSeq w) (fun j=>hw (j+1)) r) ∘ₖ L

instance cloneSpinSuffixKernel_markov (hF : controlledLog C F) (K : Kernel ℝ Ω) [IsMarkovKernel K]
    (l : ℕ) (w : ℕ→ℝ) (hw : ∀ j,0≤w j) (r : ℝ) :
    IsMarkovKernel (cloneSpinSuffixKernel hF K l w hw r) := by
  induction l generalizing w with
  | zero => change IsMarkovKernel K; infer_instance
  | succ l ih =>
    unfold cloneSpinSuffixKernel
    dsimp only
    have hG := Classical.choose_spec (heat_tree_control (w:=shiftSeq w) l (fun _=>r)
      hF (fun j=>hw (j+1)))
    have hx : IsMarkovKernel (⟨spatialLaw (heatTower (shiftSeq w) (fun _=>r) l F) (w 0) r,
      spatial_meas hG (hw 0) r⟩ : Kernel ℝ ℝ) := ⟨spatial_prob hG (w 0) r⟩
    have := ih (shiftSeq w) (fun j=>hw (j+1))
    infer_instance

theorem clone_spin_suffix_kernel_read (hF : controlledLog C F) (K : Kernel ℝ Ω) [IsMarkovKernel K]
    {B : Ω→ℝ} (hB : Tame B) (r : ℝ) (l : ℕ) (w : ℕ→ℝ) (hw : ∀ j,0≤w j) (x : ℝ) :
    (∫ p,B p ∂cloneSpinSuffixKernel hF K l w hw r x) =
      pull r w l F (fun y=>∫ p,B p ∂K y) x := by
  induction l generalizing w x with
  | zero => rfl
  | succ l ih =>
    let G := heatTower (shiftSeq w) (fun _=>r) l F
    let hG := Classical.choose_spec (heat_tree_control (w:=shiftSeq w) l (fun _=>r)
      hF (fun j=>hw (j+1)))
    let L : Kernel ℝ ℝ := ⟨spatialLaw G (w 0) r,spatial_meas hG (hw 0) r⟩
    let K' := cloneSpinSuffixKernel hF K l (shiftSeq w) (fun j=>hw (j+1)) r
    have hL : IsMarkovKernel L := ⟨spatial_prob hG (w 0) r⟩
    have hK' : IsMarkovKernel K' := cloneSpinSuffixKernel_markov hF K l (shiftSeq w) (fun j=>hw (j+1)) r
    have hh : Integrable B ((K' ∘ₖ L) x) := tame_int hB
    change (∫ p,B p ∂(K' ∘ₖ L) x)=_
    rw [Kernel.integral_comp hh]
    have eK (y : ℝ) : (∫ p,B p ∂K' y) =
        pull r (shiftSeq w) l F (fun y=>∫ p,B p ∂K y) y :=
      ih (shiftSeq w) (fun j=>hw (j+1)) y
    change (∫ y,(∫ p,B p ∂K' y) ∂L x)=_
    simp_rw [eK]
    have hZ : Tame (fun y=>∫ p,B p ∂K y) := by
      obtain ⟨m,c,hc⟩ := hB
      refine ⟨(m.stronglyMeasurable.integral_kernel (κ:=K)).measurable,c,fun y=>?_⟩
      have := IsMarkovKernel.isProbabilityMeasure (κ:=K) y
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C:=c)
        (ae_of_all _ (fun p=>by rw [Real.norm_eq_abs]; exact hc p))).trans_eq (by simp)
    have hZ' := clone_scalar_pull_tame hF hZ (shiftSeq w) (fun j=>hw (j+1)) r l
    change (∫ y,pull r (shiftSeq w) l F (fun y=>∫ p,B p ∂K y) y ∂spatialLaw G (w 0) r x)=_
    rw [spatial_integral hZ'.1,pull_left]

variable {M A₀ : Ω→ℝ}

/-- Quantitative Cauchy control holds simultaneously over the
entire unit ball of actual bounded measurable loop tests,
not merely one test at a time. -/
theorem clone_actual_suffix_all_test_cauchy (hM : Measurable M) (hA : Measurable A₀)
    (hCap : ∀ p,|M p|≤1) (hA0 : ∀ p,|A₀ p|≤C) (u : ℝ)
    {t : ℕ→ℝ} {k : ℕ→ℕ} (ht : Tendsto t atTop (𝓝 s)) (hk : Tendsto k atTop atTop)
    (ε : ℝ) (he : 0<ε) :
    let F := ScalarCascade.terminalValue μ M A₀ u
    let K := ScalarCascade.cloneTerminalKernel μ M A₀ u hM hA
    ∃ N : ℕ,∀ n≥N,∀ m≥N,∀ (B : Ω→ℝ),Measurable B→(∀ p,|B p|≤1)→∀ x,
      |cloneActualFullSuffixRead β α F (fun y=>∫ p,B p ∂K y) (t n) (k n) x-
       cloneActualFullSuffixRead β α F (fun y=>∫ p,B p ∂K y) (t m) (k m) x|<ε := by
  intro F K
  let θ := ε/2
  have hθ : 0<θ := half_pos he
  let d := ε*θ/16
  have hd : 0<d := by unfold d; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (clone_uniform_rescaled_suffix_all_unit (β:=β) (α:=α) ht hk hd)
  refine ⟨N,fun n hn m hm B hB hB0 x=>?_⟩
  let Ft := ScalarCascade.terminalValue μ M (fun p=>A₀ p+θ*B p) u
  have hFt := clone_bounded_tested_terminal_control (μ:=μ) hM (hA.add (hB.const_mul θ)) hCap
    (C:=C+|θ|) (fun p=>by
      refine (abs_add_le ..).trans (add_le_add (hA0 p) ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hB0 p)) u
  have hF := clone_bounded_tested_terminal_control (μ:=μ) hM hA hCap hA0 u
  have a := abs_lt.mp (hN n hn F _ hF.1 hF.2 x)
  have b := abs_lt.mp (hN m hm F _ hF.1 hF.2 x)
  have a' := abs_lt.mp (hN n hn Ft _ hFt.1 hFt.2 x)
  have b' := abs_lt.mp (hN m hm Ft _ hFt.1 hFt.2 x)
  let J := fun j=>cloneActualFullSuffixRead β α F (fun y=>∫ p,B p ∂K y) (t j) (k j) x
  have e (j : ℕ) : θ*J j≤cloneRescaledSuffixGrid β α Ft (t j) (k j) x-
      cloneRescaledSuffixGrid β α F (t j) (k j) x ∧
      cloneRescaledSuffixGrid β α Ft (t j) (k j) x-
      cloneRescaledSuffixGrid β α F (t j) (k j) x≤θ*J j+θ^2/2 := by
    let w := slabMass (rescaledLaw (t j) α) (k j)
    let r := width (flowScale β (t j)) (k j)
    have E := clone_scalar_actual_tested_sandwich (μ:=μ) hM hA hCap hA0 hB hB0 u θ
       w (fun i=>slab_unit (α:=rescaledLaw (t j) α) (k j) i) r x (k j+1)
    have e₀ : treeSite (flowScale β (t j)) (k j) = (fun _=>r) := rfl
    simp only [J,cloneActualFullSuffixRead,cloneRescaledSuffixGrid,e₀]
    exact E
  change |J n-J m|<ε
  rw [abs_lt]
  have lower : -ε*θ<(J n-J m)*θ := by
    have en := (e n).2
    have em := (e m).1
    dsimp only [d,θ] at a b a' b' en em ⊢
    nlinarith only [en,em,a.1,a.2,b.1,b.2,a'.1,a'.2,b'.1,b'.2,sq_pos_of_pos he]
  have upper : (J n-J m)*θ<ε*θ := by
    have en := (e n).1
    have em := (e m).2
    dsimp only [d,θ] at a b a' b' en em ⊢
    nlinarith only [en,em,a.1,a.2,b.1,b.2,a'.1,a'.2,b'.1,b'.2,sq_pos_of_pos he]
  exact ⟨lt_of_mul_lt_mul_right lower hθ.le,lt_of_mul_lt_mul_right upper hθ.le⟩

end SK
end
end
#print axioms SK.clone_spin_suffix_kernel_read
#print axioms SK.clone_actual_suffix_all_test_cauchy

/- END EXACT SOURCE SKCloneActualSuffixKernelFinite.lean -/

/- BEGIN EXACT SOURCE SKCloneConditionalKernelTV.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Uniform bounded-test Cauchy is strong enough to produce an
actual countably additive limiting kernel. This deliberately
does not infer a law merely from unrelated testwise limits. -/
theorem clone_actual_kernel_of_uniform_cauchy (K : ℕ→Kernel X Ω)
    (hk : ∀ n,IsMarkovKernel (K n))
    (h : ∀ ε>0,∃ N : ℕ,∀ n≥N,∀ m≥N,∀ x S,MeasurableSet S→
      |(K n x).real S-(K m x).real S|<ε) :
    ∃ L : Kernel X Ω, IsMarkovKernel L ∧
      ∀ ε>0,∀ᶠ n in atTop,∀ x S,MeasurableSet S→|(K n x).real S-(L x).real S|<ε := by
  classical
  have hLim (x : X) (S : Set Ω) (hs : MeasurableSet S) :
      ∃ v : ℝ,Tendsto (fun n=>(K n x).real S) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr (fun ε he=>?_ )
    obtain ⟨N,hN⟩ := h ε he
    exact ⟨N,fun n hn m hm=>by simpa only [Real.dist_eq] using hN n hn m hm x S hs⟩
  let v (x : X) (S : Set Ω) := if hs : MeasurableSet S then (hLim x S hs).choose else 0
  have spec (x : X) (S : Set Ω) (hs : MeasurableSet S) :
      Tendsto (fun n=>(K n x).real S) atTop (𝓝 (v x S)) := by
    simp only [v,dif_pos hs]
    exact (hLim x S hs).choose_spec
  have nn (x : X) (S : Set Ω) (hs : MeasurableSet S) : 0≤v x S :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (spec x S hs) (Eventually.of_forall (fun n=>
      show (0:ℝ)≤(K n x).real S from measureReal_nonneg))
  have zer (x : X) : v x ∅=0 :=
    tendsto_nhds_unique (spec x ∅ MeasurableSet.empty) (by simp)
  have uno (x : X) : v x univ=1 := by
    apply tendsto_nhds_unique (spec x univ MeasurableSet.univ)
    have e (n : ℕ) : (K n x).real univ=1 := by
      have := (hk n).isProbabilityMeasure x
      exact probReal_univ
    simp_rw [e]
    exact tendsto_const_nhds
  have unif (ε : ℝ) (he : 0<ε) :
      ∃ N : ℕ,∀ n≥N,∀ x S,MeasurableSet S→|(K n x).real S-v x S|<ε := by
    obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
    refine ⟨N,fun n hn x S hs=>?_⟩
    have E := ((spec x S hs).const_sub ((K n x).real S)).abs
    exact (le_of_tendsto E (eventually_atTop.mpr
      ⟨N,fun m hm=>(hN n hn m hm x S hs).le⟩)).trans_lt (half_lt_self he)
  have mU (x : X) (f : ℕ→Set Ω) (hf : ∀ j,MeasurableSet (f j))
      (hd : Pairwise (Disjoint on f)) :
      ENNReal.ofReal (v x (⋃ j,f j))=∑' j,ENNReal.ofReal (v x (f j)) := by
    let U (n : ℕ) := ⋃ j∈Finset.range n,f j
    have hm (n : ℕ) : MeasurableSet (U n) :=
      (Finset.finite_toSet _).measurableSet_biUnion (fun j _=>hf j)
    have hmono : Monotone U := fun n m hn=>biUnion_mono (by
      intro i hi
      exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hn)) (fun _ _=>Subset.rfl)
    have hU : (⋃ n,U n)=⋃ j,f j := by
      ext p
      simp only [U,mem_iUnion,Finset.mem_range]
      constructor
      · rintro ⟨n,j,_,hj⟩
        exact ⟨j,hj⟩
      · rintro ⟨j,hj⟩
        exact ⟨j+1,j,Nat.lt_succ_self j,hj⟩
    have hfin (n : ℕ) : v x (U n)=∑ j∈Finset.range n,v x (f j) := by
      have hs := tendsto_finsetSum (Finset.range n) (fun j _=>spec x (f j) (hf j))
      have e (m : ℕ) : (K m x).real (U n)=∑ j∈Finset.range n,(K m x).real (f j) := by
        have := (hk m).isProbabilityMeasure x
        exact measureReal_biUnion_finset (fun i _ j _ h=>hd h) (fun j _=>hf j)
      exact tendsto_nhds_unique (spec x (U n) (hm n)) (hs.congr' (Eventually.of_forall (fun m=>(e m).symm)))
    have hstep : Tendsto (fun n=>v x (U n)) atTop (𝓝 (v x (⋃ j,f j))) := by
      refine Metric.tendsto_nhds.mpr (fun ε he=>?_ )
      obtain ⟨n,hn⟩ := unif (ε/3) (by positivity)
      have := (hk n).isProbabilityMeasure x
      have hc := tendsto_measure_iUnion_atTop (μ:=K n x) hmono
      rw [hU] at hc
      have hc' : Tendsto (fun m=>(K n x).real (U m)) atTop (𝓝 ((K n x).real (⋃ j,f j))) :=
        (ENNReal.tendsto_toReal (measure_ne_top (K n x) _)).comp hc
      filter_upwards [Metric.tendsto_nhds.mp hc' (ε/3) (by positivity)] with m hm'
      have e₁ := abs_lt.mp (hn n le_rfl x (U m) (hm m))
      have e₂ := abs_lt.mp (hn n le_rfl x (⋃ j,f j) (.iUnion hf))
      rw [Real.dist_eq,abs_lt] at hm' ⊢
      constructor <;> linarith only [e₁.1,e₁.2,e₂.1,e₂.2,hm'.1,hm'.2]
    have e := (ENNReal.continuous_ofReal.tendsto _).comp hstep
    have g := ENNReal.tendsto_nat_tsum (fun j=>ENNReal.ofReal (v x (f j)))
    refine tendsto_nhds_unique e (g.congr' (Eventually.of_forall fun n=>?_))
    change (∑ j∈Finset.range n,ENNReal.ofReal (v x (f j)))=ENNReal.ofReal (v x (U n))
    rw [hfin,ENNReal.ofReal_sum_of_nonneg (fun j _=>nn x (f j) (hf j))]
  let ν (x : X) := Measure.ofMeasurable (fun S _=>ENNReal.ofReal (v x S))
    (by rw [zer]; exact ENNReal.ofReal_zero) (fun {f} hf hd=>mU x f hf hd)
  have vν (x : X) (S : Set Ω) (hs : MeasurableSet S) : (ν x).real S=v x S := by
    rw [Measure.real_def,show ν x S=ENNReal.ofReal (v x S) from Measure.ofMeasurable_apply S hs,
      ENNReal.toReal_ofReal (nn x S hs)]
  let L : Kernel X Ω := ⟨ν,Measure.measurable_of_measurable_coe ν (fun S hs=>by
    simp_rw [show ∀ x,ν x S=ENNReal.ofReal (v x S) from fun x=>Measure.ofMeasurable_apply S hs]
    exact (measurable_of_tendsto_metrizable (fun n=>((K n).measurable_coe hs).ennreal_toReal)
      (tendsto_pi_nhds.mpr fun x=>spec x S hs)).ennreal_ofReal)⟩
  have hL : IsMarkovKernel L := ⟨fun x=>⟨by
    change ν x univ=1
    rw [Measure.ofMeasurable_apply univ MeasurableSet.univ,uno,ENNReal.ofReal_one]⟩⟩
  refine ⟨L,hL,fun ε he=>?_⟩
  obtain ⟨N,hN⟩ := unif ε he
  refine eventually_atTop.mpr ⟨N,fun n hn x S hs=>?_⟩
  change |(K n x).real S-(ν x).real S|<ε
  rw [vν x S hs]
  exact hN n hn x S hs

end SK
end
end
#print axioms SK.clone_actual_kernel_of_uniform_cauchy

/- END EXACT SOURCE SKCloneConditionalKernelTV.lean -/

/- BEGIN EXACT SOURCE SKCloneConditionalKernelActual.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace SK

variable {Ω : Type} [MeasurableSpace Ω]

set_option maxHeartbeats 1200000 in
/-- Uniform event pressure controls all test expectations of one
fixed pair of probability laws. The exact factor two is the
length of the layer-cake interval for a test in [-1,1]. -/
theorem clone_bounded_integral_of_event_gap {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (hd : ∀ S,MeasurableSet S→|μ.real S-ν.real S|≤ε)
    {B : Ω→ℝ} (hB : Measurable B) (hB0 : ∀ p,|B p|≤1) :
    |(∫ p,B p ∂μ)-(∫ p,B p ∂ν)|≤2*ε := by
  let F := fun p=>B p+1
  have ht : Tame B := ⟨hB,1,hB0⟩
  have hf : Tame F := tame_add ht (tame_const 1)
  have hlo (p : Ω) : 0≤F p := by have e := (abs_le.mp (hB0 p)).1; dsimp [F]; linarith
  have hhi (p : Ω) : F p≤2 := by have e := (abs_le.mp (hB0 p)).2; dsimp [F]; linarith
  have funX (ξ : Measure Ω) [IsProbabilityMeasure ξ] :
      (∫ p,B p ∂ξ)+1=∫ t in Ioc (0:ℝ) 2,ξ.real {p | t≤F p} := by
    rw [← show (∫ p,F p ∂ξ)=(∫ p,B p ∂ξ)+1 by
      rw [show F=(fun p=>B p+1) from rfl,integral_add (tame_int ht) (integrable_const 1),
      integral_const,probReal_univ,one_smul]]
    exact (tame_int hf).integral_eq_integral_Ioc_meas_le (ae_of_all _ hlo) (ae_of_all _ hhi)
  let vol : Measure ℝ := volume.restrict (Ioc 0 2)
  have hvol : vol.real univ=2 := by
    rw [Measure.real_def,show vol univ=volume (Ioc (0:ℝ) 2) by simp [vol],Real.volume_Ioc]
    simp
  have hvolFin : IsFiniteMeasure vol := ⟨by
    change volume.restrict (Ioc (0:ℝ) 2) univ<∞
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hint (ξ : Measure Ω) [IsProbabilityMeasure ξ] :
      Integrable (fun t=>ξ.real {p | t≤F p}) vol := by
    have anti : Antitone (fun t : ℝ=>ξ.real {p | t≤F p}) := by
      intro a b h
      exact measureReal_mono (fun p hp=>h.trans hp) (measure_ne_top ξ _)
    refine Integrable.of_bound anti.measurable.aestronglyMeasurable 1
      (ae_of_all _ (fun t=>?_ ))
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have H : (∫ p,B p ∂μ)-(∫ p,B p ∂ν)=∫ t,(μ.real {p | t≤F p}-ν.real {p | t≤F p}) ∂vol := by
    rw [integral_sub (hint μ) (hint ν)]
    change _=(∫ t in Ioc (0:ℝ) 2,μ.real {p | t≤F p})-
      (∫ t in Ioc (0:ℝ) 2,ν.real {p | t≤F p})
    rw [← funX μ,← funX ν]
    ring
  rw [H,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=ε) (ae_of_all _ (fun t=>?_))).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact hd _ (measurableSet_le measurable_const hf.1)
  · rw [hvol]
    ring

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {M A : Ω→ℝ}
    {C β s : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- The actual continuum conditional spin law at the split is
one honest probability kernel, valid simultaneously for all
bounded measurable loop tests. Its finite approximants use
the exact original normalized Pass12 scalar branch. -/
theorem clone_actual_continuum_conditional_kernel (hM : Measurable M) (hA : Measurable A)
    (hCap : ∀ p,|M p|≤1) (hA0 : ∀ p,|A p|≤C) (u : ℝ)
    {t : ℕ→ℝ} {k : ℕ→ℕ} (ht : Tendsto t atTop (𝓝 s)) (hk : Tendsto k atTop atTop) :
    let F := ScalarCascade.terminalValue μ M A u
    let K := ScalarCascade.cloneTerminalKernel μ M A u hM hA
    ∃ L : Kernel ℝ Ω,IsMarkovKernel L ∧
      ∀ ε>0,∀ᶠ n in atTop,∀ x (B : Ω→ℝ),Measurable B→(∀ p,|B p|≤1)→
        |cloneActualFullSuffixRead β α F (fun y=>∫ p,B p ∂K y) (t n) (k n) x-
          (∫ p,B p ∂L x)|<ε := by
  intro F K
  have hF : controlledLog |F 0| F := (clone_bounded_tested_terminal_control (μ:=μ) hM hA hCap hA0 u).1
  have hK : IsMarkovKernel K := ScalarCascade.clone_terminal_kernel_markov hM hA hCap hA0 u
  let R (n : ℕ) := cloneSpinSuffixKernel hF K (k n+1) (slabMass (rescaledLaw (t n) α) (k n))
    (fun _=>measureReal_nonneg) (width (flowScale β (t n)) (k n))
  have hR (n : ℕ) : IsMarkovKernel (R n) :=
    cloneSpinSuffixKernel_markov hF K _ _ _ _
  have hread (n : ℕ) (x : ℝ) {B : Ω→ℝ} (hB : Tame B) :
      (∫ p,B p ∂R n x)=cloneActualFullSuffixRead β α F (fun y=>∫ p,B p ∂K y) (t n) (k n) x :=
    clone_spin_suffix_kernel_read hF K hB _ _ _ _ x
  have hpre (ε : ℝ) (he : 0<ε) : ∃ N : ℕ,∀ n≥N,∀ m≥N,∀ x S,MeasurableSet S→
      |(R n x).real S-(R m x).real S|<ε := by
    obtain ⟨N,hN⟩ := clone_actual_suffix_all_test_cauchy (μ:=μ) (β:=β) (α:=α) hM hA hCap hA0 u ht hk ε he
    refine ⟨N,fun n hn m hm x S hs=>?_⟩
    let B : Ω→ℝ := S.indicator 1
    have hb : Measurable B := measurable_const.indicator hs
    have hb₀ (p : Ω) : |B p|≤1 := by unfold B; by_cases hp : p∈S <;> simp [hp]
    have e := hN n hn m hm B hb hb₀ x
    change |cloneActualFullSuffixRead β α F (fun y=>∫ p,B p ∂K y) (t n) (k n) x-
      cloneActualFullSuffixRead β α F (fun y=>∫ p,B p ∂K y) (t m) (k m) x|<_ at e
    rw [← hread n x ⟨hb,1,hb₀⟩,← hread m x ⟨hb,1,hb₀⟩] at e
    simpa only [B,integral_indicator_one hs] using e
  obtain ⟨L,hL,hRlim⟩ := clone_actual_kernel_of_uniform_cauchy R hR hpre
  refine ⟨L,hL,fun ε he=>?_ ⟩
  filter_upwards [hRlim (ε/4) (by positivity)] with n hn x B hb hc
  have := (hR n).isProbabilityMeasure x
  have := hL.isProbabilityMeasure x
  rw [← hread n x ⟨hb,1,hc⟩]
  exact (clone_bounded_integral_of_event_gap (fun S hs=>(hn x S hs).le) hb hc).trans_lt (by linarith)

end SK
end
end
#print axioms SK.clone_bounded_integral_of_event_gap
#print axioms SK.clone_actual_continuum_conditional_kernel

/- END EXACT SOURCE SKCloneConditionalKernelActual.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalUniformSplitRemove.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

/-- Reduce the exact original grouped clock at the physical top
T to its first b regular cells while preserving each literal
normalized spin test. The original dynamic zero-static cell and
the final short independent physical cell are both consumed. -/
theorem clone_original_uniform_remove_final_cells {Γ β T : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (d k b a : ℕ) (ha : a≤b) (hT : level k b≤T)
    (X : Kern) {B : (Fin d→History 1)→ℝ} (hB : Tame B)
    (α : Measure ↥Band) :
    let t := cloneOriginalUniformCut k b T
    let s := level k a
    let w := clonePhysicalGroupWeight d (b+1) s t (cloneOriginalUniformCutMass α k b)
    let U := clonePhysicalStaticDriver (d:=d) (cloneOriginalCommonWidth β s t) (cloneOriginalPrivateWidth β s t)
    let F := fun T=>cloneActualTerminalLog Γ β X T 0 B
    let Z := fun T y=>∫ p,B p ∂cloneGroupSpinKernel (I:=Fin d) hΓ hβ X T y
    cloneGroupBackward (F T) (b+2) U w=cloneGroupBackward (F (level k b)) b U w ∧
      cloneGroupRead (F T) (Z T) (b+2) U w=cloneGroupRead (F (level k b)) (Z (level k b)) b U w := by
  intro t s w U F Z
  have h := clone_original_uniform_cut_clock k b a T ha hT
  have hs : t a=s := h.2.1
  have hb : t (b+1)=T := h.2.2.1
  have hb' : t (b+2)=T := h.2.2.2.1
  have hm : Monotone t := h.2.2.2.2
  have hW := clone_original_split_clock_widths β s t hm a hs
  have hR := clone_original_uniform_cut_width (T:=T) hβ k b
  have hA : t b=level k b := by simp [t,cloneOriginalUniformCut]
  have hZeroW := clone_original_final_static_width_zero β s (b+1) t (by simp only [hb,hb',Nat.add_assoc])
  have hU0 : (fun j=>U (b+1+j)) 0=0 := by
    funext i j
    cases j <;> simp only [add_zero,U,clonePhysicalStaticDriver,hZeroW.1,hZeroW.2,Pi.zero_apply,ite_self]
  have z := clone_group_zero_static_cell (F T) (Z T) (fun j=>U (b+1+j)) (w (b+1)) hU0
  have hWa : ∀ j<1,w (b+1+j)=w (b+1) := by
    intro j h
    rw [show j=0 by omega,add_zero]
  obtain ⟨z₁,z₂⟩ := clone_group_prefix_congr (F T) (Z T) 1 (fun j=>U (b+1+j))
    (fun j=>U (b+1+j)) (fun j=>w (b+1+j)) (fun _=>w (b+1)) (fun _ _=>rfl) hWa
  rw [z.1] at z₁
  rw [z.2] at z₂
  have hU1 : U b=clonePhysicalStaticDriver (d:=d) 0 (fun _=>cutSigma β (level k b) T) 0 := by
    funext i j
    have e : cloneOriginalScalarWidth β t b=cutSigma β (level k b) T := hR.2
    simp only [U,clonePhysicalStaticDriver,(hW.2 b ha).1,(hW.2 b ha).2,e,Pi.zero_apply]
  have hw1 : w b=1 := by
    have e : ¬t b<s := not_lt_of_ge (hs.symm.le.trans (hm ha))
    simp only [w,clonePhysicalGroupWeight,show ¬b+1≤b by omega,if_false,e,
      cloneOriginalUniformCutMass,lt_irrefl,if_false]
  let U' := clonePhysicalStaticDriver (d:=d) 0 (fun _=>cutSigma β (level k b) T)
  have hU' (j : ℕ) (hj : j<1) : (fun j=>U (b+j)) j=U' j := by
    rw [show j=0 by omega]
    simpa only [add_zero] using hU1
  have hw' (j : ℕ) (hj : j<1) : (fun j=>w (b+j)) j=(fun _ : ℕ=>1) j := by
    simpa only [show j=0 by omega,add_zero] using hw1
  obtain ⟨e₁,e₂⟩ := clone_group_prefix_congr (F T) (Z T) 1 (fun j=>U (b+j)) U'
    (fun j=>w (b+j)) (fun _=>1) hU' hw'
  have z' := clone_original_short_private_cell hΓ hβ X hT d hB
  change cloneGroupBackward (F T) 1 U' (fun _=>1)=F (level k b) ∧
    cloneGroupRead (F T) (Z T) 1 U' (fun _=>1)=Z (level k b) at z'
  rw [z'.1] at e₁
  rw [z'.2] at e₂
  constructor
  · rw [show b+2=(b+1)+1 by omega,clone_group_tower_append _ _ (b+1) 1,z₁,
      clone_group_tower_append _ _ b 1,e₁]
  · rw [show b+2=(b+1)+1 by omega,clone_group_read_append _ _ (b+1) 1,z₁,z₂,
      clone_group_read_append _ _ b 1,e₁,e₂]

end SK
end
end
#print axioms SK.clone_original_uniform_remove_final_cells

/- END EXACT SOURCE SKCloneOriginalUniformSplitRemove.lean -/

/- END EXACT SOURCE SKCloneJointKernelSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalRegularSplitPredictor.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

/-- Everything on the left is the original physically admissible
finite grouped Gaussian comparison. On the right are the exact
regular scalar Pass12 predictor and zero-test price, at the
same split and with the true terminal tape laws. -/
theorem clone_original_uniform_split_predictor {Γ β T : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (d k b a : ℕ) (hd : 0<d) (ha : a≤b) (hT : level k b≤T)
    (X : Kern) (B : Fin d→History 1→ℝ) (hB : ∀ i,Measurable (B i))
    (hb : ∀ i p,|B i p|≤1) (α : Measure ↥Band) [IsProbabilityMeasure α] :
    let t := cloneOriginalUniformCut k b T
    let s := level k a
    let w := clonePhysicalGroupWeight d (b+1) s t (cloneOriginalUniformCutMass α k b)
    let U := clonePhysicalStaticDriver (d:=d) (cloneOriginalCommonWidth β s t) (cloneOriginalPrivateWidth β s t)
    let B' := fun p : Fin d→History 1=>∏ i,B i (p i)
    let F := fun T=>cloneActualTerminalLog Γ β X T 0 B'
    let Z := fun T y=>∫ p,B' p ∂cloneGroupSpinKernel (I:=Fin d) hΓ hβ X T y
    let q := level k b
    let Fq := printedScalarTerminal Γ β X q
    let r := width β k
    let w₀ := slabMass α k
    let w₁ := fun j=>w₀ (a+j)
    cloneGroupBackward (F T) (b+2) U w 0 =
      (d:ℝ)*heatTower w₀ (fun _=>r) b Fq 0 ∧
    cloneGroupRead (F T) (Z T) (b+2) U w 0 =
      pull r w₀ a (heatTower w₁ (fun _=>r) (b-a) Fq)
        (fun y=>∏ i,pull r w₁ (b-a) Fq (cloneOriginalSingleSpinRead hΓ hβ X q (B i)) y) 0 := by
  intro t s w U B' F Z q Fq r w₀ w₁
  have hB' : Tame B' := by
    refine ⟨Finset.measurable_fun_prod _ (fun i _=>(hB i).comp (measurable_pi_apply i)),1,fun p=>?_⟩
    unfold B'
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>hb i (p i))
  have e := clone_original_uniform_remove_final_cells hΓ hβ d k b a ha hT X hB' α
  change cloneGroupBackward (F T) (b+2) U w=cloneGroupBackward (F q) b U w ∧
    cloneGroupRead (F T) (Z T) (b+2) U w=cloneGroupRead (F q) (Z q) b U w at e
  rw [e.1,e.2]
  have hClock := clone_original_uniform_cut_clock k b a T ha hT
  have ha' : t a=s := hClock.2.1
  have hW := clone_original_split_clock_widths β s t hClock.2.2.2.2 a ha'
  have hR := clone_original_uniform_cut_width (T:=T) hβ k b
  have hRW (j : ℕ) (hj : j<b) : cloneOriginalScalarWidth β t j=r := hR.1 j hj
  let U₀ := clonePhysicalStaticDriver (d:=d) (fun _=>r) 0
  let U₁ := clonePhysicalStaticDriver (d:=d) 0 (fun _=>r)
  let ww := fun j=>w₀ j/(d:ℝ)
  have u₀ (j : ℕ) (hj : j<a) : U j=U₀ j := by
    funext i x
    simp only [U,U₀,clonePhysicalStaticDriver,(hW.1 j hj).1,(hW.1 j hj).2,
      hRW j (hj.trans_le ha),Pi.zero_apply]
  have u₁ (j : ℕ) (hj : j<b-a) : U (a+j)=U₁ j := by
    funext i x
    have hh := hW.2 (a+j) (by omega)
    simp only [U,U₁,clonePhysicalStaticDriver,hh.1,hh.2,hRW _ (by omega : a+j<b),
      Pi.zero_apply]
  have w₀' (j : ℕ) (hj : j<a) : w j=ww j := by
    have ee : t j<s := by
      change (if j≤b then level k j else T)<level k a
      rw [if_pos (hj.le.trans ha)]
      unfold level
      apply div_lt_div_of_pos_right _ (by positivity)
      exact_mod_cast hj
    have hk : j<b := hj.trans_le ha
    simp only [w,ww,clonePhysicalGroupWeight,ee,if_true,show ¬b+1≤j by omega,if_false,
      cloneOriginalUniformCutMass,hk,w₀]
  have w₁' (j : ℕ) (hj : j<b-a) : w (a+j)=w₁ j := by
    have ee : ¬t (a+j)<s := not_lt_of_ge (ha'.symm.le.trans (hClock.2.2.2.2 (by omega : a≤a+j)))
    have hk : a+j<b := by omega
    simp only [w,clonePhysicalGroupWeight,ee,show ¬b+1≤a+j by omega,if_false,
      cloneOriginalUniformCutMass,hk,if_true,w₁,w₀]
  obtain ⟨ee₁,ee₂⟩ := clone_group_prefix_congr (F q) (Z q) (b-a) (fun j=>U (a+j)) U₁
    (fun j=>w (a+j)) w₁ u₁ w₁'
  let M := cloneGroupBackward (F q) (b-a) U₁ w₁
  let Y := cloneGroupRead (F q) (Z q) (b-a) U₁ w₁
  have E₁ : cloneGroupBackward (F q) b U w=cloneGroupBackward M a U₀ ww := by
    rw [← Nat.add_sub_of_le ha,clone_group_tower_append _ _ a (b-a),ee₁]
    exact (clone_group_prefix_congr M Y a U U₀ w ww u₀ w₀').1
  have E₂ : cloneGroupRead (F q) (Z q) b U w=cloneGroupRead M Y a U₀ ww := by
    rw [← Nat.add_sub_of_le ha,clone_group_read_append _ _ a (b-a),ee₁,ee₂]
    exact (clone_group_prefix_congr M Y a U U₀ w ww u₀ w₀').2
  rw [E₁,E₂]
  have eV := clone_zero_test_original_split_value hΓ hβ hd X q B' w₀ (fun _=>r)
    (fun _=>measureReal_nonneg) a (b-a) 0
  rw [Nat.add_sub_of_le ha] at eV
  have eR := clone_original_split_finite_predictor hΓ hβ hd X q B hB hb a (b-a) w₀ w₁
    (fun _=>measureReal_nonneg) (fun _=>measureReal_nonneg) r r 0
  exact ⟨eV,eR⟩

end SK
end
end
#print axioms SK.clone_original_uniform_split_predictor

/- END EXACT SOURCE SKCloneOriginalRegularSplitPredictor.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalCenterRetarget.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {I : Type} [Fintype I] {d n k b a : ℕ} {Γ β T : ℝ}

def cloneOriginalPerCopyWord (β : ℝ) (word : I→Fin d) (i : Fin d) (p : History 1) : ℝ :=
  ∏ _j∈Finset.univ.filter (fun j=>word j=i),timeMean β (0:Fin 1) p

theorem clone_original_per_copy_word (β : ℝ) (word : I→Fin d) :
    (∀ i,Measurable (cloneOriginalPerCopyWord β word i)) ∧
    (∀ i p,|cloneOriginalPerCopyWord β word i p|≤1) ∧
    clonePhysicalTerminalMonomial β word=(fun p=>∏ i,cloneOriginalPerCopyWord β word i (p i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    exact Finset.measurable_fun_prod _ (fun _ _=>(mean_tame β (0:Fin 1)).1)
  · intro i p
    unfold cloneOriginalPerCopyWord
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun _ _=>mean_abs β (0:Fin 1) p)
  · funext p
    unfold clonePhysicalTerminalMonomial cloneOriginalPerCopyWord
    exact (Finset.prod_fiberwise' (Finset.univ : Finset I) word
      (fun i=>timeMean β (0:Fin 1) (p i))).symm

theorem clone_original_group_center_retarget (P ρ ρ' : Kern) (hP : ‖P‖=1) (s s' ε : ℝ) :
    cloneExactGroupWindow (n:=n) β (cloneGroupTerminal d P ρ s) ε ⊆
      cloneExactGroupWindow β (cloneGroupTerminal d P ρ' s') (ε+(‖ρ-ρ'‖+|s-s'|)) := by
  apply clone_group_window_shift
  intro i j
  by_cases e : i=j
  · simpa only [cloneGroupTerminal,e,if_true] using (le_add_of_nonneg_right (abs_nonneg (s-s')) :
      ‖ρ-ρ'‖≤‖ρ-ρ'‖+|s-s'|)
  · simp only [cloneGroupTerminal,e,if_false,← sub_smul,norm_smul,Real.norm_eq_abs,hP,mul_one]
    exact le_add_of_nonneg_left (norm_nonneg _)

theorem clone_original_squared_norm_retarget (ρ ρ' : Kern) :
    |‖ρ‖^2-‖ρ'‖^2|≤‖ρ-ρ'‖*(2*‖ρ‖+‖ρ-ρ'‖) := by
  have f (A B : Kern) : ‖A‖-‖B‖≤‖A-B‖ := by
    have e := norm_add_le (A-B) B
    rw [sub_add_cancel] at e
    linarith only [e]
  have g : ‖ρ'‖-‖ρ‖≤‖ρ-ρ'‖ := by simpa only [norm_sub_rev ρ' ρ] using f ρ' ρ
  rw [show ‖ρ‖^2-‖ρ'‖^2=(‖ρ‖-‖ρ'‖)*(‖ρ‖+‖ρ'‖) by ring,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine mul_le_mul (abs_le.mpr ⟨by linarith only [g],f ρ ρ'⟩)
    (by linarith only [g]) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

theorem clone_original_uniform_cost_retarget {α : Measure ↥Band} [IsProbabilityMeasure α]
    (hd : 0<d) (ha : a≤b) (P ρ ρ' : Kern) (hP : ‖P‖=1) (hT : level k b≤T)
    (hρ : T≤‖ρ‖) (hρ' : T≤‖ρ'‖) :
    let t := cloneOriginalUniformCut k b T
    let s := level k a
    let w := clonePhysicalGroupWeight d (b+1) s t (cloneOriginalUniformCutMass α k b)
    let cost := fun D : Kern=>∑ j∈Finset.range (b+2),w j*
      (cloneCompensatorSlope d (b+1) β s P D t j)^2/2
    |cost ρ-cost ρ'|≤(d:ℝ)*β^2/4*(‖ρ-ρ'‖*(2*‖ρ‖+‖ρ-ρ'‖)) := by
  intro t s w cost
  have a₀ := clone_original_uniform_cut_exact_cost (α:=α) (β:=β) d k b a hd ha P ρ hP hT hρ
  have a₁ := clone_original_uniform_cut_exact_cost (α:=α) (β:=β) d k b a hd ha P ρ' hP hT hρ'
  let S := (∑ j∈Finset.range b,slabMass α k j*squareStep k j)-level k b^2
  have e₀ : cost ρ=(d:ℝ)*β^2/4*(S+‖ρ‖^2) := by
    exact a₀.trans (by unfold S; ring)
  have e₁ : cost ρ'=(d:ℝ)*β^2/4*(S+‖ρ'‖^2) := by
    exact a₁.trans (by unfold S; ring)
  rw [e₀,e₁,show (d:ℝ)*β^2/4*(S+‖ρ‖^2)-(d:ℝ)*β^2/4*(S+‖ρ'‖^2) =
    (d:ℝ)*β^2/4*(‖ρ‖^2-‖ρ'‖^2) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤(d:ℝ)*β^2/4)]
  exact mul_le_mul_of_nonneg_left (clone_original_squared_norm_retarget ρ ρ') (by positivity)

end SK
end
end
#print axioms SK.clone_original_per_copy_word
#print axioms SK.clone_original_group_center_retarget
#print axioms SK.clone_original_uniform_cost_retarget

/- END EXACT SOURCE SKCloneOriginalCenterRetarget.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalRegularCutMesh.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {α : Measure ↥Band} [IsProbabilityMeasure α] {β T s q : ℝ}

/-- In the virtual Pass12 continuation all cells whose right
endpoint is strictly beyond the true scalar support are exactly
unit mass, including atoms at the physical cap. -/
theorem clone_original_slab_unit_above_support (hα : ∀ᵐ z ∂α,z.val≤q)
    {k j : ℕ} (h : q<level k (j+1)) : slabMass α k j=1 := by
  have he : {z : ↥Band | z.val<level k (j+1)} =ᵐ[α] univ := by
    filter_upwards [hα] with z hz
    exact propext (iff_of_true (hz.trans_lt h) (mem_univ z))
  rw [slabMass,Measure.real_def,measure_congr he,measure_univ,ENNReal.toReal_one]

theorem clone_original_unit_grid_width_variance (β : ℝ) (k j : ℕ) :
    (width β k)^2=β^2*(level k (j+1)-level k j) := by
  unfold width level
  rw [div_pow,Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem clone_original_unit_grid_tail_variance (β : ℝ) (k b : ℕ) (hb : b≤k) :
    (cutSigma β (level k (b+1)) 1)^2=β^2*(1-level k (b+1)) ∧
    (cutSigma β (level k (b+1)) 1)^2=((k-b:ℕ):ℝ)*(width β k)^2 := by
  have hq : level k (b+1)≤1 := (level_mono k (by omega : b+1≤k+1)).trans_eq (level_top k)
  have hS : (cutSigma β (level k (b+1)) 1)^2=β^2*(1-level k (b+1)) :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq))
  refine ⟨hS,?_⟩
  rw [hS,width,div_pow,Real.sq_sqrt (by positivity),Nat.cast_sub hb]
  unfold level
  push_cast
  field_simp
  ring

theorem clone_original_floor_mesh_geometry (hS : s∈Icc (0:ℝ) 1) (hT : T∈Ico (0:ℝ) 1)
    (hST : s≤T) (k : ℕ) :
    let a := clockIndex k s
    let b := clockIndex k T
    a≤b ∧ b≤k ∧ level k a≤s ∧ level k b≤T ∧ T<level k (b+1) := by
  intro a b
  have hb := inner_index k hT
  have ha : a≤b := by
    unfold a b clockIndex
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hST (by positivity))
  have hTb : level k b≤T := (left_index k (t:=T) ⟨hT.1,hT.2.le⟩).2.1
  have hCross : T<level k b+1/((k:ℝ)+1) := (left_index k (t:=T) ⟨hT.1,hT.2.le⟩).2.2
  have edge : level k b+1/((k:ℝ)+1)=level k (b+1) := by
    unfold level
    rw [Nat.cast_succ,add_div]
  rw [edge] at hCross
  exact ⟨ha,by omega,(left_index k hS).2.1,hTb,hCross⟩

theorem clone_original_floor_suffix_length {s : ℝ} (hS : s∈Ico (0:ℝ) 1) :
    Tendsto (fun k=>k-clockIndex k s) atTop atTop := by
  refine tendsto_atTop.mpr (fun A=>?_ )
  have hδ : 0<1-s := sub_pos.mpr hS.2
  have e := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hδ
  filter_upwards [e.eventually_ge_atTop ((A:ℝ)+s)] with k hk
  have hk' : clockIndex k s≤k := by have o := inner_index k hS; omega
  have H : (A:ℝ)≤((k-clockIndex k s:ℕ):ℝ) := by
    rw [Nat.cast_sub hk']
    have h := Nat.floor_le (mul_nonneg hS.1 (by positivity : 0≤(k:ℝ)+1))
    change ((clockIndex k s):ℝ)≤s*((k:ℝ)+1) at h
    nlinarith only [h,hk]
  exact_mod_cast H

end SK
end
end
#print axioms SK.clone_original_slab_unit_above_support
#print axioms SK.clone_original_unit_grid_tail_variance
#print axioms SK.clone_original_floor_mesh_geometry
#print axioms SK.clone_original_floor_suffix_length

/- END EXACT SOURCE SKCloneOriginalRegularCutMesh.lean -/

/- END EXACT SOURCE SKCloneOriginalJointSplitNativeSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalScalarCutConcrete.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Γ β T s q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- The actual restricted original model's physical short-circle
cut replaces a virtual full Pass12 suffix at only one crossing
cell. This simultaneously compares its zero-test heat value and
its normalized physical spin read, uniformly in the start. -/
theorem clone_original_scalar_cut_concrete (hΓ : 0≤Γ) (hβ : 0<β)
    (hS : s∈Icc (0:ℝ) 1) (hT : T∈Ico (0:ℝ) 1) (hST : s≤T)
    (hQT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q) (X : Kern)
    (B : History 1→ℝ) (hB : Measurable B) (hcap : ∀ p,|B p|≤1)
    (k : ℕ) {θ : ℝ} (hθ : 0<θ) (x : ℝ) :
    let a := clockIndex k s
    let b := clockIndex k T
    let w := fun j=>slabMass α k (a+j)
    let r := width β k
    let F := printedScalarTerminal Γ β X
    let G := fun T=>cloneOriginalSingleSpinRead hΓ hβ X T B
    |heatTower w (fun _=>r) (k+1-a) (F 1) x -
      heatTower w (fun _=>r) (b-a) (F (level k b)) x|≤2*heatModulus r ∧
    |pull r w (k+1-a) (F 1) (G 1) x - pull r w (b-a) (F (level k b)) (G (level k b)) x|≤
      (4*heatModulus r+θ^2/2)/θ := by
  intro a b w r F G
  have g := clone_original_floor_mesh_geometry hS hT hST k
  have hab : a≤b := g.1
  have hb : b≤k := g.2.1
  have hCross : T<level k (b+1) := g.2.2.2.2
  have h₁ : level k b≤level k (b+1) := level_mono k (by omega)
  have h₂ : level k (b+1)≤1 := (level_mono k (by omega : b+1≤k+1)).trans_eq (level_top k)
  let u := cutSigma β (level k (b+1)) 1
  have hu : u^2=β^2*(1-level k (b+1)) := (clone_original_unit_grid_tail_variance β k b hb).1
  have hv : u^2=((k-b:ℕ):ℝ)*r^2 := (clone_original_unit_grid_tail_variance β k b hb).2
  have hr : r^2=β^2*(level k (b+1)-level k b) := clone_original_unit_grid_width_variance β k b
  have hm : inMass w := fun j=>slab_unit (α:=α) k (a+j)
  have hTail (i : ℕ) (hi : i∈Ico (b-a+1) (b-a+1+(k-b))) : w i=1 := by
    have hl : b - a + 1 ≤ i := hi.1
    have hI : b+1≤a+i+1 := by omega
    exact clone_original_slab_unit_above_support hα (hQT.trans_lt (hCross.trans_le (level_mono k hI)))
  have hk : k+1-a=(b-a)+1+(k-b) := by omega
  have := free_prob hΓ hβ 1
  have hM := (mean_tame β (0:Fin 1)).1
  have hA := (local_tilt_tame β X 1).1
  have hMC := mean_abs β (0:Fin 1)
  obtain ⟨C,hAC⟩ := (local_tilt_tame β X 1).2
  rw [hk]
  exact ⟨clone_bounded_tested_terminal_cut_price (μ:=freeLoops 1 Γ β) hM hA hMC hAC
    h₁ h₂ hr hu w hm (b-a) (k-b) (hm (b-a)) hTail hv x,
    clone_scalar_actual_cut_read_error (μ:=freeLoops 1 Γ β) hM hA hMC hAC hB hcap hθ
      h₁ h₂ hr hu w hm (b-a) (k-b) hTail hv x⟩

end SK
end
end
#print axioms SK.clone_original_scalar_cut_concrete

/- END EXACT SOURCE SKCloneOriginalScalarCutConcrete.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalFinitePressureOnMesh.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n d : ℕ} {I W : Type} [Fintype I] [Fintype W]

/-- Literal original constrained group pressure on the valid
physical approximation clock. This produces both the exact
cut cost and exact scalar predicted physical monomial for the
N-first bound, with the finite competitor arity error retained. -/
theorem clone_original_finite_pressure_on_mesh {Γ β T ε θ : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (hn : 0<n) (hd : 0<d) (hε : 0≤ε) (k b a : ℕ) (ha : a≤b) (hT : level k b≤T)
    (u : I→ClockVector) {A : Kern} (hA : positiveClock A) (word : W→Fin d)
    (α : Measure ↥Band) [IsProbabilityMeasure α]
    (hE : cloneFreeGroup n (Fin d) Γ β
      (cloneExactGroupWindow β (cloneGroupTerminal d (probeMark hβ 0)
        (cloneFiniteTerminalCenter hβ T u A) (level k a)) ε)≠0) :
    let ρ := cloneFiniteTerminalCenter hβ T u A
    let X := (β^2/2) • ρ
    let t := cloneOriginalUniformCut k b T
    let s := level k a
    let w := clonePhysicalGroupWeight d (b+1) s t (cloneOriginalUniformCutMass α k b)
    let R := cloneCompensatorSlope d (b+1) β s (probeMark hβ 0) ρ t
    let q := level k b
    let Fq := printedScalarTerminal Γ β X q
    let r := width β k
    let w₀ := slabMass α k
    let w₁ := fun j=>w₀ (a+j)
    let P := pull r w₀ a (heatTower w₁ (fun _=>r) (b-a) Fq)
      (fun y=>∏ i,pull r w₁ (b-a) Fq
        (cloneOriginalSingleSpinRead hΓ hβ X q (cloneOriginalPerCopyWord β word i)) y) 0
    let cost := (d:ℝ)*(β^2/4)*((∑ j∈Finset.range b,slabMass α k j*squareStep k j)+‖ρ‖^2-q^2)
    (n:ℝ)*(∫ g,cloneRestrictedSamplePressure Γ β θ
      (cloneGroupTerminal d (probeMark hβ 0) ρ s) ε word g ∂disorder n) ≤
      (n:ℝ)*((d:ℝ)*heatTower w₀ (fun _=>r) b Fq 0-cost+θ*P+θ^2/2)+
        Real.sqrt n*(∑ j∈Finset.range (b+2),levelFee (w j) (R j))+
        (n:ℝ)*β^2*(d:ℝ)^2*ε^2/4 := by
  intro ρ X t s w R q Fq r w₀ w₁ P cost
  let U := clonePhysicalStaticDriver (d:=d) (cloneOriginalCommonWidth β s t) (cloneOriginalPrivateWidth β s t)
  let B := clonePhysicalTerminalMonomial β word
  let F := cloneActualTerminalLog Γ β X T 0 B
  let K := cloneGroupSpinKernel (I:=Fin d) hΓ hβ X T
  let Z := fun y=>∫ p,B p ∂K y
  have hClock := clone_original_uniform_cut_clock k b a T ha hT
  have ht : t 0=0 := hClock.1
  have ha' : t a=s := hClock.2.1
  have hTb : t (b+1)=T := hClock.2.2.1
  have hTb' : t (b+2)=T := hClock.2.2.2.1
  have hm : Monotone t := hClock.2.2.2.2
  have hs : 0≤s := by unfold s level; positivity
  have hST : s≤t (b+1) := ha'.symm.le.trans (hm (by omega))
  have hL : t (b+1+1)=t (b+1) := hTb'.trans hTb.symm
  have hA' := clone_original_uniform_cut_mass (α:=α) k b
  have hw := clone_physical_group_weight_bounds d (b+1) hd s t _ hA'.1 hA'.2 hm
  have hP := clone_original_per_copy_word β word
  have hB : Tame B := by
    unfold B
    rw [hP.2.2]
    refine ⟨Finset.measurable_fun_prod _ (fun i _=>(hP.1 i).comp (measurable_pi_apply i)),1,fun p=>?_⟩
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>hP.2.1 i (p i))
  have hZ : Tame Z := by
    refine ⟨(hB.1.stronglyMeasurable.integral_kernel (κ:=K)).measurable,1,fun y=>?_⟩
    have := IsMarkovKernel.isProbabilityMeasure (κ:=K) y
    change |∫ p,B p ∂K y|≤1
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C:=1) (ae_of_all _ (fun p=>?_))).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    change |clonePhysicalTerminalMonomial β word p|≤1
    rw [hP.2.2,Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>hP.2.1 i (p i))
  have hSl : controlledLog |printedScalarTerminal Γ β X T 0| (printedScalarTerminal Γ β X T) := by
    refine ⟨(continuous_iff_continuousAt.mpr fun y=>
      (scalar_terminal_actual_mean hΓ hβ X T y).continuousAt).measurable,fun y=>?_⟩
    rw [add_comm]
    exact terminal_linear hΓ hβ X T y
  have hF : cloneVecControlled ((d:ℝ)*|printedScalarTerminal Γ β X T 0|) F := by
    rw [show F=fun y=>∑ i,printedScalarTerminal Γ β X T (y i) from
      funext (clone_actual_terminal_log_zero hΓ hβ X T B)]
    exact clone_separable_vector_control hSl
  have hh := clone_original_uniform_split_predictor hΓ hβ d k b a hd ha hT X _
    hP.1 hP.2.1 α
  rw [← hP.2.2] at hh
  change cloneGroupBackward F (b+2) U w 0=(d:ℝ)*heatTower w₀ (fun _=>r) b Fq 0 ∧
    cloneGroupRead F Z (b+2) U w 0=P at hh
  have hCost := clone_original_uniform_cut_exact_cost (α:=α) (β:=β) d k b a hd ha
    (probeMark hβ 0) ρ (clone_static_probe_unit hβ) hT (clone_finite_center_norm hβ u hA)
  change (∑ j∈Finset.range (b+2),w j*(R j)^2/2)=cost at hCost
  have rr := clone_original_finite_tested_price (θ:=θ) hΓ hβ hs hε hn
    (b+1) t ht hm hST hL u hA word w hw.1 (fun j=>hw.2 (Nat.le_succ j))
  simp only [hTb] at rr
  have rr := rr hE hF
  let η := cloneGroupBiasMarch hF (b+2) U w (fun j=>(hw.1 j).1)
  have hInt : Integrable B ((K ∘ₖ η) 0) := tame_int hB
  have read : (∫ p,B p ∂(K ∘ₖ η) 0)=P := by
    rw [Kernel.integral_comp hInt]
    exact (clone_group_read_march hF hZ (b+2) U w (fun j=>(hw.1 j).1) 0).symm.trans hh.2
  change _≤(n:ℝ)*(cloneGroupBackward F (b+2) U w 0-
    (∑ j∈Finset.range (b+2),w j*(R j)^2/2)+θ*(∫ p,B p ∂(K ∘ₖ η) 0)+θ^2/2)+_+_ at rr
  rw [hh.1,hCost,read] at rr
  exact rr

end SK
end
end
#print axioms SK.clone_original_finite_pressure_on_mesh

/- END EXACT SOURCE SKCloneOriginalFinitePressureOnMesh.lean -/

/- END EXACT SOURCE SKCloneOriginalPhysicalPressureNativeSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneCommonSplitReadStability.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {I : Type} [Fintype I] {F G : ℝ→ℝ} {C D ε δ θ : ℝ}

/-- Quantitative stability of the actual common prefix under
independent re-pricing and change of the terminal mixed read.
Neither error is multiplied by the number of prefix cells. -/
theorem clone_common_split_read_stable (hF : controlledLog C F) (hG : controlledLog D G)
    (hPrice : ∀ y,|F y-G y|≤ε) {A B : ℝ→ℝ}
    (hA : Tame A) (hB : Tame B) (hBc : ∀ y,|B y|≤1)
    (hRead : ∀ y,|A y-B y|≤δ) (hθ : 0<θ)
    (w : ℕ→ℝ) (hw : inMass w) (s : ℝ) (l : ℕ) :
    |pull s w l F A 0-pull s w l G B 0|≤δ+(2*ε+θ^2/2)/θ := by
  have he := clone_scalar_march_read_stable hF hG hB hBc hPrice w hw s l hθ
  let ν := march w s l F
  have : IsProbabilityMeasure ν := march_prob hF (fun j=>(hw j).1) s l
  have h := norm_integral_le_of_norm_le_const (μ:=ν) (C:=δ)
    (ae_of_all _ (fun y=>by rw [Real.norm_eq_abs]; exact hRead y))
  rw [Real.norm_eq_abs,integral_sub (tame_int hA) (tame_int hB),probReal_univ,mul_one] at h
  have ef := march_pull hF (fun j=>(hw j).1) s l hA
  have eb := march_pull hF (fun j=>(hw j).1) s l hB
  have eg := march_pull hG (fun j=>(hw j).1) s l hB
  change |(∫ y,A y ∂march w s l F)-(∫ y,B y ∂march w s l F)|≤_ at h
  rw [ef,eb] at h
  rw [eb,eg] at he
  exact (abs_sub_le _ (pull s w l F B 0) _).trans (add_le_add h he)

end SK
end
end
#print axioms SK.clone_common_split_read_stable

/- END EXACT SOURCE SKCloneCommonSplitReadStability.lean -/
