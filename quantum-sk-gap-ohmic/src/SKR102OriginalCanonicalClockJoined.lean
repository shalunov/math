module

public import SKColdCenteredTwoPinMesh
public import SKOriginalCommonRatePRing
public import SKColdPhysicalTwoPinTranslation
public import SKR102OriginalRatePActionBridge
public import SKR102OriginalStrictRingIdentification
public import SKR102OriginalExactWarmGate
public import SKOneTapeOriginalClosedLaw

@[expose] public section


-- SOURCE SKR102RatePContinuousBathPair

noncomputable section
open Set Filter Topology MeasureTheory Marked Transfer
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

private theorem actualBathDistinctAction_abs_uniform {r : ℕ} {h β B : ℝ} (hsc : β=h*(r:ℝ))
    {P : ℝ→ℝ} (hK : ∀ x,|P x|≤B) (x : Fin (r+1)→ℝ) (y : PathP) :
    |distinctCyclicAction h P x y|≤β^2*B/2 := by
  let U (i j : Fin r) := P (x j.castSucc-x i.castSucc)*
    (signP y (x i.castSucc)*signP y (x j.castSucc))
  have hU (i j : Fin r) : |U i j|≤B := by
    simpa only [U,abs_mul,signUnitP,one_mul,mul_one] using hK (x j.castSucc-x i.castSucc)
  have hi (i : Fin r) : |∑ j : Fin r,U i j|≤(r:ℝ)*B := by
    apply (Finset.abs_sum_le_sum_abs (U i) Finset.univ).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using (Finset.sum_le_sum fun j (_ : j∈(Finset.univ : Finset (Fin r)))=>hU i j)
  have hD : |∑ i : Fin r,∑ j : Fin r,U i j|≤(r:ℝ)*((r:ℝ)*B) := by
    apply (Finset.abs_sum_le_sum_abs (fun i=>∑ j : Fin r,U i j) Finset.univ).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using (Finset.sum_le_sum fun i (_ : i∈(Finset.univ : Finset (Fin r)))=>hi i)
  change |(h^2/2)*∑ i : Fin r,∑ j : Fin r,U i j|≤_
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤h^2/2),hsc]
  exact (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by ring)

def continuousCyclicQuadratureWeight {β : ℝ} (hβ : 0<β) (K : ℝ→ℝ) (m : ℕ) (y : PathP) : ℝ :=
  let g := physicalPeriodGrid β hβ
  Real.exp (distinctCyclicAction (g.step m) K
    (centeredCycleGrid (m+1) (g.step m)) y)

theorem continuousCyclicQuadratureWeight_meas {β : ℝ} (hβ : 0<β) (K : ℝ→ℝ) (m : ℕ) :
    Measurable (continuousCyclicQuadratureWeight hβ K m) := by
  apply Real.measurable_exp.comp
  unfold distinctCyclicAction
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.mul ((signCoordP _).mul (signCoordP _))

theorem continuousCyclicQuadratureWeight_uniform {β : ℝ} (hβ : 0<β) {K : ℝ→ℝ}
    {B : ℝ} (hBK : ∀ s,|K s|≤B) (m : ℕ) (y : PathP) :
    Real.exp (-(β^2*B/2))≤continuousCyclicQuadratureWeight hβ K m y ∧
      |continuousCyclicQuadratureWeight hβ K m y|≤Real.exp (β^2*B/2) := by
  let g := physicalPeriodGrid β hβ
  have h := abs_le.mp (actualBathDistinctAction_abs_uniform (physicalPeriodGrid_scale β hβ m)
    hBK (centeredCycleGrid (m+1) (g.step m)) y)
  exact ⟨Real.exp_le_exp.mpr h.1,by
    unfold continuousCyclicQuadratureWeight
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr h.2⟩

/-- Same physical distinct-weight quadrature, now for an arbitrary
bounded convergent sampled test, under any normalized path law. In
particular this does not require the centered finite clock path law
to be globally a RateP law. -/
theorem continuous_cyclic_quadrature_test_limit
    {ν : Measure PathP} [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) {B : ℝ} (hB : 0≤B) (hBK : ∀ s,|K s|≤B)
    {F : ℕ→PathP→ℝ} {f : PathP→ℝ} (hF : ∀ m,Measurable (F m))
    (hBound : ∀ m y,|F m y|≤1)
    (hLimit : ∀ y,Tendsto (fun m=>F m y) atTop (𝓝 (f y))) :
    Tendsto (fun m=>ratioP ν (continuousCyclicQuadratureWeight hβ K m) (F m)) atTop
      (𝓝 (freeResponse ν (β/2) K f)) := by
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  let x (m : ℕ) := centeredCycleGrid (q m) (g.step m)
  let P := K
  have hPC : Continuous P := hC
  have hsc (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  have hqR (m : ℕ) : g.step m*(q m:ℝ)=β/2 := by
    rw [hsc m]
    simp only [r,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hGrid : ∀ᶠ m in atTop,∀ y,
      freeMeshAction g m (β/2) P y=inclusiveCyclicAction (g.step m) P (x m) y := by
    filter_upwards [g.left.eventually (eventually_ge_atTop (β/2)),
      g.right.eventually (eventually_ge_atTop (β/2))] with m hL hR y
    rw [←hqR m] at hL hR ⊢
    have h₁ : q m≤(g.root m).val := by
      exact_mod_cast (mul_le_mul_iff_right₀ (g.pos m)).mp hL
    have h₂ : (g.root m).val+q m≤g.edges m := by
      have hh := (mul_le_mul_iff_right₀ (g.pos m)).mp hR
      have h' : ((g.root m).val:ℝ)+q m≤g.edges m := by linarith
      exact_mod_cast h'
    exact inclusive_cyclic_action_eq g m (q m) h₁ h₂ _ y
  let err (m : ℕ) := (β*g.step m+(g.step m)^2/2)*B
  have herr : Tendsto err atTop (𝓝 0) := by
    have h := ((g.fine.const_mul β).add ((g.fine.pow 2).div_const 2)).mul_const B
    simpa only [err,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_div,add_zero,zero_mul] using h
  have hErr : ∀ᶠ m in atTop,∀ y,
      |freeMeshAction g m (β/2) P y-distinctCyclicAction (g.step m) P (x m) y|≤err m := by
    filter_upwards [hGrid] with m hm y
    rw [hm y]
    exact cyclic_duplicate_error _ _ (hsc m) hBK (x m) y
  have hA (y : PathP) : Tendsto (fun m=>distinctCyclicAction (g.step m) P (x m) y) atTop
      (𝓝 (freeAction (β/2) P y)) := by
    have h1 := boundedMeshAction_limit g (β/2) hPC hB hBK y
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using h1.sub herr)
      (by simpa only [add_zero] using h1.add herr)
    · filter_upwards [hErr] with m h
      have hh := (abs_le.mp (h y)).2
      linarith only [hh]
    · filter_upwards [hErr] with m h
      have hh := (abs_le.mp (h y)).1
      linarith only [hh]
  have hW (y : PathP) : Tendsto (fun m=>continuousCyclicQuadratureWeight hβ K m y)
      atTop (𝓝 (freeWeight (β/2) P y)) := (Real.continuous_exp.tendsto _).comp (hA y)
  have hWB (m : ℕ) (y : PathP) : |continuousCyclicQuadratureWeight hβ K m y|≤Real.exp (β^2*B/2) :=
    (continuousCyclicQuadratureWeight_uniform hβ hBK m y).2
  unfold freeResponse ratioP
  refine Tendsto.div ?_ ?_ (freeWeight_pos hPC.measurable hBK (β/2)).ne'
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (β^2*B/2))
      (Eventually.of_forall fun m=>((continuousCyclicQuadratureWeight_meas hβ K m).mul (hF m)).aestronglyMeasurable)
      (Eventually.of_forall fun m=>Eventually.of_forall fun y=>?_ )
      (integrable_const _) (Eventually.of_forall fun y=>(hW y).mul (hLimit y))
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (hWB m y) (hBound m y) (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (β^2*B/2))
      (Eventually.of_forall fun m=>(continuousCyclicQuadratureWeight_meas hβ K m).aestronglyMeasurable)
      (Eventually.of_forall fun m=>Eventually.of_forall fun y=>?_ )
      (integrable_const _) (Eventually.of_forall hW)
    simpa only [Real.norm_eq_abs] using hWB m y

end SKCold

namespace SK.PhysicalRenewal.Mehl
open SKCold SKCold.Winding

/-- For an arbitrary bounded continuous actual bath on the centered
circle, the verified finite clock and RateP closed path measures give
the same fully normalized pair response. No line periodization,
antitonicity or positivity of an invented unfolded kernel is needed. -/
theorem original_centered_continuous_bath_pair_eq_RateP
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β s t : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) {B : ℝ} (hB : 0≤B) (hBK : ∀ x,|K x|≤B)
    (hs : |s|<β/2) (ht : |t|<β/2) :
    freeResponse (physicalLoopPrior (originalCenteredClockMeasure Γ β) β) (β/2)
      K (fun y=>signP y s*signP y t)=
      freeResponse (physicalLoopPrior μ β) (β/2) K (fun y=>signP y s*signP y t) := by
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  let x (m : ℕ) := centeredCycleGrid (q m) (g.step m)
  let z (m : ℕ) (v : ℝ) := rightSampleDisp g m v
  let u (m : ℕ) (v : ℝ) := g.step m*(z m v:ℝ)
  let P := K
  let V := physicalLoopPrior (originalCenteredClockMeasure Γ β) β
  let U := physicalLoopPrior μ β
  let _ : IsProbabilityMeasure V := original_centered_loop_prior_probability prior hΓ hβ
  let _ : IsProbabilityMeasure U := physicalLoopPrior_probability prior hΓ hβ
  let W := continuousCyclicQuadratureWeight hβ K
  let F (m : ℕ) := fun y=>signP y (u m s)*signP y (u m t)
  have hu (v : ℝ) : Tendsto (fun m=>u m v) atTop (𝓝 v) :=
    (timeLimit g v).congr (fun m=>(rightSampleDisp_time g m v).symm)
  have hr (v : ℝ) : ∀ᶠ m in atTop,v≤u m v := by
    filter_upwards [cellEvent g v] with m h
    change v≤g.step m*(rightSampleDisp g m v:ℝ)
    rw [rightSampleDisp_time]
    exact h.2.le
  have hPin (y : PathP) (v : ℝ) :
      Tendsto (fun m=>signP y (u m v)) atTop (𝓝 (signP y v)) := by
    apply tendsto_const_nhds.congr'
    exact (bitRight y (hu v) (hr v)).mono (fun m hm=>by simp only [signP,hm])
  have hF (m : ℕ) : Measurable (F m) := (signCoordP _).mul (signCoordP _)
  have hBound (m : ℕ) (y : PathP) : |F m y|≤1 := by unfold F; rw [abs_mul,signUnitP,signUnitP,one_mul]
  have hLim (y : PathP) : Tendsto (fun m=>F m y) atTop (𝓝 (signP y s*signP y t)) :=
    (hPin y s).mul (hPin y t)
  have hV := continuous_cyclic_quadrature_test_limit (ν:=V) hβ hC hB hBK hF hBound hLim
  have hU := continuous_cyclic_quadrature_test_limit (ν:=U) hβ hC hB hBK hF hBound hLim
  have hsc (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  have hqR (m : ℕ) : g.step m*(q m:ℝ)=β/2 := by
    rw [hsc m]
    simp only [r,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hx (m : ℕ) : StrictMono (x m) := by
    intro i j hij
    unfold x centeredCycleGrid
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (by exact_mod_cast hij) _) (g.pos m)
  have hLeft (m : ℕ) : x m 0= -β/2 := by
    unfold x centeredCycleGrid
    simp only [Fin.val_zero,Nat.cast_zero,zero_sub,mul_neg,hqR]
    ring
  have hRight (m : ℕ) : x m (Fin.last (r m))=β/2 := by
    unfold x centeredCycleGrid
    simp only [Fin.val_last]
    rw [←hqR m]
    change g.step m*(((2*q m:ℕ):ℝ)-(q m:ℝ))=g.step m*(q m:ℝ)
    push_cast
    ring
  have hEq : (fun m=>ratioP V (W m) (F m))=ᶠ[atTop] (fun m=>ratioP U (W m) (F m)) := by
    filter_upwards [(hu s).eventually (Ioo_mem_nhds (abs_lt.mp hs).1 (abs_lt.mp hs).2),
      (hu t).eventually (Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)] with m hs' ht'
    have hTag (v : ℝ) (h : u m v∈Ioo (-(β/2)) (β/2)) :
        ∃ j : Fin (r m+1),x m j=u m v := by
      have hL : g.step m*(-(q m:ℝ))≤g.step m*(z m v:ℝ) := by
        rw [mul_neg,hqR]
        exact h.1.le
      have hR : g.step m*(z m v:ℝ)<g.step m*(q m:ℝ) := by rw [hqR]; exact h.2
      have hl : -(q m:ℤ)≤z m v := by exact_mod_cast (mul_le_mul_iff_right₀ (g.pos m)).mp hL
      have hh : z m v<(q m:ℤ) := by exact_mod_cast (mul_lt_mul_iff_right₀ (g.pos m)).mp hR
      let j : Fin (r m+1) := ⟨((q m:ℤ)+z m v).toNat,by dsimp [r]; omega⟩
      have hv' : ((j.val:ℕ):ℤ)=(q m:ℤ)+z m v := Int.toNat_of_nonneg (by omega)
      have hvR : (j.val:ℝ)=(q m:ℝ)+(z m v:ℝ) := by exact_mod_cast hv'
      refine ⟨j,?_⟩
      change g.step m*((j.val:ℝ)-(q m:ℝ))=g.step m*(z m v:ℝ)
      rw [hvR]
      ring
    obtain ⟨i,hi⟩ := hTag s hs'
    obtain ⟨j,hj⟩ := hTag t ht'
    have h0 := centered_clock_weighted_cycle_sample_matches (h:=g.step m)
      prior hΓ hβ (r m) (x m) (hx m) (hLeft m) (hRight m) P i j
    rw [hi,hj] at h0
    exact h0
  exact tendsto_nhds_unique (hV.congr' hEq) hU

end SK.PhysicalRenewal.Mehl

#print axioms SKCold.continuous_cyclic_quadrature_test_limit
#print axioms SK.PhysicalRenewal.Mehl.original_centered_continuous_bath_pair_eq_RateP
end

-- SOURCE SKR102RatePPeriodicFiniteSlide

noncomputable section
open Set Filter Topology MeasureTheory Marked Transfer Finset
open scoped ENNReal Classical BigOperators
namespace SKCold.Current
open SKCold SKCold.Winding

/-- Arrays of a de facto periodic continuous bath are already genuine
cyclic arrays; do not manufacture a monotone integrable line kernel
before applying the original finite physical law. -/
def actualPeriodicArray (n : ℕ) (h : ℝ) (P : ℝ→ℝ) (i j : Fin (n+1)) : ℝ :=
  (h^2/2)*P (h*((j.val:ℝ)-i.val))

def actualPeriodicRingAction (n : ℕ) (Γ h : ℝ) (P : ℝ→ℝ)
    (σ : ZMod (n+1)→Parity) : ℝ :=
  (∑ i : ZMod (n+1),meshFreeBond (Marked.rho Γ h)*spinChar (σ i+σ (i+1)))+
    ∑ i : ZMod (n+1),∑ j : ZMod (n+1),
      actualPeriodicArray n h P ((finResidue n).symm i) ((finResidue n).symm j)*
        spinChar (σ i+σ j)

private theorem actualPeriodicRingAction_relabel (n : ℕ) (Γ h : ℝ) (P : ℝ→ℝ)
    (σ : ZMod (n+1)→Parity) :
    actualPeriodicRingAction n Γ h P σ =
      bondAction cyclicSrc (cyclicDst (Nat.succ_pos n))
        (fullRingMatrixJ (meshFreeBond (Marked.rho Γ h)) (actualPeriodicArray n h P))
        (spinRelabel (finResidue n).symm σ) := by
  unfold actualPeriodicRingAction bondAction
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [cyclicSrc,cyclicDst,fullRingMatrixJ,Sum.elim_inl,Sum.elim_inr,id_eq,
    spinRelabel,Equiv.coe_fn_mk,Function.comp_apply,Equiv.symm_symm]
  congr 1
  · symm
    apply Fintype.sum_equiv (finResidue n)
    intro i
    rw [cyclicNext_residue]

private theorem actualPeriodicArray_residue_translate (n : ℕ) {β h : ℝ}
    (hb : β=h*((n+1:ℕ):ℝ)) {P : ℝ→ℝ} (hp : Function.Periodic P β)
    (i j a : ZMod (n+1)) :
    actualPeriodicArray n h P ((finResidue n).symm (i+a)) ((finResidue n).symm (j+a))=
      actualPeriodicArray n h P ((finResidue n).symm i) ((finResidue n).symm j) := by
  let e := finResidue n
  let d (i j : ZMod (n+1)) : ℤ := ((e.symm j).val:ℤ)-(e.symm i).val
  have hcast (i j : ZMod (n+1)) : (d i j:ZMod (n+1))=j-i := by
    have c (u : ZMod (n+1)) : ((e.symm u).val:ZMod (n+1))=u :=
      (finResidue_apply n (e.symm u)).symm.trans (e.apply_symm_apply u)
    simp only [d,Int.cast_sub,Int.cast_natCast,c]
  have e0 : (d i j:ZMod (n+1))=(d (i+a) (j+a):ZMod (n+1)) := by
    simp only [hcast,add_sub_add_right_eq_sub]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (d i j) (d (i+a) (j+a)) (n+1)).mp e0
  have hr : (d (i+a) (j+a):ℝ)-(d i j:ℝ)=((n+1:ℕ):ℝ)*(k:ℝ) := by exact_mod_cast hk
  have hΔ : h*(d (i+a) (j+a):ℝ)=h*(d i j:ℝ)+(k:ℝ)*β := by
    rw [hb]
    linear_combination h*hr
  unfold actualPeriodicArray
  have c (u v : ZMod (n+1)) : (d u v:ℝ)=((e.symm v).val:ℝ)-(e.symm u).val := by simp [d]
  change (h^2/2)*P (h*(((e.symm (j+a)).val:ℝ)-(e.symm (i+a)).val))=
    (h^2/2)*P (h*(((e.symm j).val:ℝ)-(e.symm i).val))
  rw [←c (i+a) (j+a),←c i j,hΔ,hp.int_mul k]

private theorem actualPeriodicRing_pair_slide (n : ℕ) {β h Γ : ℝ}
    (hb : β=h*((n+1:ℕ):ℝ)) {P : ℝ→ℝ} (hp : Function.Periodic P β)
    (i j a : ZMod (n+1)) :
    spinExpect (actualPeriodicRingAction n Γ h P) (endpointParity i j)=
      spinExpect (actualPeriodicRingAction n Γ h P) (endpointParity (i+a) (j+a)) := by
  refine spinExpect_pair_transport (Equiv.addRight a) _ _ 0 ?_ i j
  intro σ
  rw [add_zero]
  unfold actualPeriodicRingAction
  congr 1
  · apply Fintype.sum_equiv (Equiv.addRight a)
    intro v
    have e₀ : (Equiv.addRight a) v+1=(Equiv.addRight a) (v+1) := by
      change v+a+1=v+1+a
      abel
    simp only [spinRelabel,Equiv.coe_fn_mk,Function.comp_apply,e₀,Equiv.symm_apply_apply]
  · apply Fintype.sum_equiv (Equiv.addRight a)
    intro v
    apply Fintype.sum_equiv (Equiv.addRight a)
    intro w
    simp only [spinRelabel,Equiv.coe_fn_mk,Function.comp_apply,Equiv.symm_apply_apply]
    rw [show (Equiv.addRight a) v=v+a from rfl,show (Equiv.addRight a) w=w+a from rfl,
      actualPeriodicArray_residue_translate n hb hp]

private theorem actualPeriodicDistinctArray_eq (n : ℕ) {h : ℝ} {x : Fin (n+2)→ℝ}
    (hx : regular h x) (P : ℝ→ℝ) (y : PathP) :
    distinctCyclicAction h P x y =
      boolArrayAction (actualPeriodicArray n h P) (fun i=>sampleP x y i.castSucc) := by
  unfold distinctCyclicAction boolArrayAction
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hx' : x j.castSucc-x i.castSucc=h*((j.val:ℝ)-i.val) := hx i.castSucc j.castSucc
  rw [hx']
  unfold actualPeriodicArray
  simp only [show sg (sampleP x y i.castSucc)=signP y (x i.castSucc) from rfl,
    show sg (sampleP x y j.castSucc)=signP y (x j.castSucc) from rfl]
  ring

/-- Exact finite physical normalization with an arbitrary periodic bath;
the new action is the genuine cyclic sample of the same literal bath. -/
theorem actual_continuous_bath_cyclic_sample_two
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β h : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hh : 0<h)
    {P : ℝ→ℝ} (hp : Function.Periodic P β)
    (n q : ℕ) (hq : n+1=2*q) (hb : β=h*((n+1:ℕ):ℝ))
    (z₁ z₂ : ℤ) (h₁L : -(q:ℤ)≤z₁) (h₁R : z₁<q) (h₂L : -(q:ℤ)≤z₂) (h₂R : z₂<q) :
    spinExpect (actualPeriodicRingAction n Γ h P) (endpointParity (project (n+1) z₁) (project (n+1) z₂)) =
      ratioP (physicalLoopPrior μ β)
        (fun y=>Real.exp (distinctCyclicAction h P (fun i : Fin (n+2)=>h*((i.val:ℝ)-q)) y))
        (fun y=>signP y (h*(z₁:ℝ))*signP y (h*(z₂:ℝ))) := by
  let x (i : Fin (n+2)) := h*((i.val:ℝ)-q)
  let idx (z : ℤ) (_ : -(q:ℤ)≤z) (_ : z<q) : Fin (n+1) := ⟨((q:ℤ)+z).toNat,by omega⟩
  let a := idx z₁ h₁L h₁R
  let b := idx z₂ h₂L h₂R
  have hc (z : ℤ) (hL : -(q:ℤ)≤z) (hR : z<q) :
      (↑(idx z hL hR).val:ℤ)=(q:ℤ)+z := Int.toNat_of_nonneg (by omega)
  have hTag (z : ℤ) (hL : -(q:ℤ)≤z) (hR : z<q) :
      x (idx z hL hR).castSucc=h*(z:ℝ) := by
    have hv : ((idx z hL hR).val:ℝ)=(q:ℝ)+(z:ℝ) := by exact_mod_cast hc z hL hR
    change h*(((idx z hL hR).val:ℝ)-q)=_
    rw [hv]
    ring
  have hqR : ((n+1:ℕ):ℝ)=2*q := by exact_mod_cast hq
  have hxc : regular h x := by intro i j; dsimp [x]; ring
  have hxl : x 0= -β/2 := by
    simp only [x,Fin.val_zero,Nat.cast_zero]
    rw [hb,hqR]
    ring
  have hxr : x (Fin.last (n+1))=β/2 := by
    change h*(((n+1:ℕ):ℝ)-q)=_
    rw [hb,hqR]
    ring
  let e := finResidue n
  have hE (z : ℤ) (hL : -(q:ℤ)≤z) (hR : z<q) :
      e (idx z hL hR)=project (n+1) z+(q:ZMod (n+1)) := by
    have hz : (((idx z hL hR).val:ℕ):ZMod (n+1))=(q:ZMod (n+1))+(z:ZMod (n+1)) := by
      simpa only [Int.cast_natCast,Int.cast_add] using
        congrArg (fun j : ℤ=>(j:ZMod (n+1))) (hc z hL hR)
    rw [finResidue_apply,hz]
    exact add_comm _ _
  calc
    _ = spinExpect (actualPeriodicRingAction n Γ h P) (endpointParity (e a) (e b)) := by
      rw [show e a=_ from hE z₁ h₁L h₁R,show e b=_ from hE z₂ h₂L h₂R]
      exact actualPeriodicRing_pair_slide n hb hp (project (n+1) z₁) (project (n+1) z₂) _
    _ = spinExpect (bondAction cyclicSrc (cyclicDst (Nat.succ_pos n))
        (fullRingMatrixJ (meshFreeBond (Marked.rho Γ h)) (actualPeriodicArray n h P)))
        (endpointParity a b) := by
      simpa only [e,Equiv.symm_apply_apply] using spinExpect_pair_transport e.symm _ _ 0
        (fun σ=>by rw [add_zero,actualPeriodicRingAction_relabel]) (e a) (e b)
    _ = _ := by
      rw [←original_closed_array_samples prior hΓ hβ hh hxc hxl hxr (actualPeriodicArray n h P)]
      simp_rw [←actualPeriodicDistinctArray_eq n hxc P]
      congr 1
      funext y
      change signP y (x a.castSucc)*signP y (x b.castSucc)=_
      rw [show x a.castSucc=_ from hTag z₁ h₁L h₁R,show x b.castSucc=_ from hTag z₂ h₂L h₂R]

/-- Relocate the two retained finite tags to their exact principal
difference under the same periodic bath and the same normalization. -/
theorem actual_continuous_bath_cyclic_sample_slide
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β h : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hh : 0<h)
    {P : ℝ→ℝ} (hp : Function.Periodic P β)
    (n q : ℕ) (hq : n+1=2*q) (hb : β=h*((n+1:ℕ):ℝ))
    (z₁ z₂ z : ℤ) (h₁L : -(q:ℤ)≤z₁) (h₁R : z₁<q) (h₂L : -(q:ℤ)≤z₂) (h₂R : z₂<q)
    (hL : -(q:ℤ)≤z) (hR : z<q) (hMod : project (n+1) z=project (n+1) z₂-project (n+1) z₁) :
    let x : Fin (n+2)→ℝ := fun i=>h*((i.val:ℝ)-q)
    let W := fun y=>Real.exp (distinctCyclicAction h P x y)
    ratioP (physicalLoopPrior μ β) W (fun y=>signP y (h*(z₁:ℝ))*signP y (h*(z₂:ℝ))) =
      ratioP (physicalLoopPrior μ β) W (fun y=>signP y 0*signP y (h*(z:ℝ))) := by
  have hq0 : 0<q := by omega
  dsimp only
  rw [←actual_continuous_bath_cyclic_sample_two prior hΓ hβ hh hp n q hq hb z₁ z₂ h₁L h₁R h₂L h₂R]
  have h0 := actual_continuous_bath_cyclic_sample_two prior hΓ hβ hh hp n q hq hb 0 z
    (by omega) (by exact_mod_cast hq0) hL hR
  simp only [project,Int.cast_zero,mul_zero] at h0
  rw [←h0,show (z:ZMod (n+1))=project (n+1) z from rfl,hMod,sub_eq_add_neg]
  simpa only [add_neg_cancel] using actualPeriodicRing_pair_slide n hb hp (project (n+1) z₁)
    (project (n+1) z₂) (-(project (n+1) z₁))

theorem actual_continuous_bath_cyclic_sample_slide_by_length
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β h : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hh : 0<h)
    {P : ℝ→ℝ} (hp : Function.Periodic P β)
    (r q : ℕ) [NeZero r] (hq : r=2*q) (hb : β=h*(r:ℝ))
    (z₁ z₂ z : ℤ) (h₁L : -(q:ℤ)≤z₁) (h₁R : z₁<q) (h₂L : -(q:ℤ)≤z₂) (h₂R : z₂<q)
    (hL : -(q:ℤ)≤z) (hR : z<q) (hMod : project r z=project r z₂-project r z₁) :
    let x : Fin (r+1)→ℝ := fun i=>h*((i.val:ℝ)-q)
    let W := fun y=>Real.exp (distinctCyclicAction h P x y)
    ratioP (physicalLoopPrior μ β) W (fun y=>signP y (h*(z₁:ℝ))*signP y (h*(z₂:ℝ))) =
      ratioP (physicalLoopPrior μ β) W (fun y=>signP y 0*signP y (h*(z:ℝ))) := by
  cases r with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    exact actual_continuous_bath_cyclic_sample_slide prior hΓ hβ hh hp n q hq hb
      z₁ z₂ z h₁L h₁R h₂L h₂R hL hR hMod

end SKCold.Current

#print axioms SKCold.Current.actual_continuous_bath_cyclic_sample_two
#print axioms SKCold.Current.actual_continuous_bath_cyclic_sample_slide
end

-- SOURCE SKR102RatePPeriodicContinuumSlide

noncomputable section
open Set Filter Topology MeasureTheory Marked Transfer
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

theorem continuous_bath_moving_pair_limit
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β s t : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) {B : ℝ} (hB : 0≤B) (hBK : ∀ z,|K z|≤B)
    {u v : ℕ→ℝ} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun m=>ratioP (physicalLoopPrior μ β) (continuousCyclicQuadratureWeight hβ K m)
      (fun y=>signP y (u m)*signP y (v m))) atTop
      (𝓝 (freeResponse (physicalLoopPrior μ β) (β/2) K (fun y=>signP y s*signP y t))) := by
  let ν := physicalLoopPrior μ β
  let _ : IsProbabilityMeasure ν := physicalLoopPrior_probability prior hΓ hβ
  let W := continuousCyclicQuadratureWeight hβ K
  let R (m : ℕ) (x y : ℝ) := ratioP ν (W m) (fun p=>signP p x*signP p y)
  have hF : Tendsto (fun m=>R m s t) atTop (𝓝 (freeResponse (physicalLoopPrior μ β) (β/2) K (fun y=>signP y s*signP y t))) :=
    continuous_cyclic_quadrature_test_limit (ν:=ν) hβ hC hB hBK
      (F:=fun _ y=>signP y s*signP y t)
      (fun m=>(signCoordP s).mul (signCoordP t))
      (fun m y=>by rw [abs_mul,signUnitP,signUnitP,one_mul])
      (fun _=>tendsto_const_nhds)
  let D := β^2*B/2
  let c := ((μ (physicalLoopEvent β))⁻¹).toReal
  let C := (Real.exp D*c)/Real.exp (-D)
  have hW (m : ℕ) : Measurable (W m) := continuousCyclicQuadratureWeight_meas hβ K m
  have hw (m : ℕ) (y : PathP) : Real.exp (-D)≤W m y ∧ |W m y|≤Real.exp D :=
    continuousCyclicQuadratureWeight_uniform hβ hBK m y
  have hZ (m : ℕ) : Real.exp (-D)≤∫ y,W m y ∂ν := by
    have hI' : Integrable (W m) ν :=
      (integrable_const (Real.exp D)).mono' (hW m).aestronglyMeasurable
        (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs]; exact (hw m y).2)
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul,mul_one] using
      integral_mono (integrable_const (Real.exp (-D))) hI' (fun y=>(hw m y).1)
  have hSwap (m : ℕ) (x y : ℝ) : R m x y=R m y x := by
    have e : (fun p : PathP=>signP p x*signP p y)=(fun p=>signP p y*signP p x) :=
      funext fun p=>mul_comm _ _
    exact congrArg (ratioP ν (W m)) e
  have hOne (m : ℕ) (a b c' : ℝ) : |R m a b-R m a c'|≤C*(1-rho Γ |c'-b|) := by
    have hZ' := (Real.exp_pos (-D)).trans_le (hZ m)
    have h := physicalLoop_weighted_pin_modulus prior hΓ hβ (hW m)
      (fun y=>(hw m y).2) hZ' a b c'
    change |R m a b-R m a c'|≤_ at h ⊢
    refine h.trans ?_
    have hK : 0≤1-rho Γ |c'-b| := by
      apply sub_nonneg.mpr
      unfold rho
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
    have hnumer : 0≤Real.exp D*(c*(1-rho Γ |c'-b|)) :=
      mul_nonneg (Real.exp_pos D).le (mul_nonneg ENNReal.toReal_nonneg hK)
    change Real.exp D*(c*(1-rho Γ |c'-b|))/(∫ y,W m y ∂ν)≤_
    refine (div_le_div_of_nonneg_left hnumer (Real.exp_pos (-D)) (hZ m)).trans_eq ?_
    unfold C
    ring
  let e (a b : ℝ) := C*(1-rho Γ |a-b|)
  have hApprox (m : ℕ) : |R m (u m) (v m)-R m s t|≤e t (v m)+e s (u m) := by
    have h₁ := hOne m (u m) (v m) t
    have h₂ := hOne m t (u m) s
    rw [hSwap m t (u m),hSwap m t s] at h₂
    exact (abs_sub_le _ (R m (u m) t) _).trans (add_le_add h₁ h₂)
  have heLim {a : ℝ} {f : ℕ→ℝ} (hf : Tendsto f atTop (𝓝 a)) :
      Tendsto (fun m=>e a (f m)) atTop (𝓝 0) := by
    have hc : Continuous (e a) := by unfold e rho; fun_prop
    simpa only [e,Function.comp_def,sub_self,abs_zero,rho,mul_zero,Real.exp_zero] using
      ((hc.tendsto a).comp hf)
  have hE := (heLim hv).add (heLim hu)
  rw [add_zero] at hE
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hE.eventually (gt_mem_nhds (half_pos hε)),
    (Metric.tendsto_nhds.mp hF) (ε/2) (half_pos hε)] with m ha hb
  rw [Real.dist_eq] at hb ⊢
  exact (abs_sub_le _ (R m s t) _).trans_lt (by linarith only [(hApprox m).trans_lt ha,hb])

theorem continuous_bath_centered_pair_translate_mod
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β t₁ t₂ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) {B : ℝ} (hB : 0≤B) (hBK : ∀ z,|K z|≤B)
    (hp : Function.Periodic K β)
    (k : ℤ) (h₁ : |t₁|<β/2) (h₂ : |t₂|<β/2)
    (hΔ : |t₂-t₁-β*(k:ℝ)|<β/2) :
    freeResponse (physicalLoopPrior μ β) (β/2) K (fun y=>signP y t₁*signP y t₂) =
      freeResponse (physicalLoopPrior μ β) (β/2) K
        (fun y=>signP y 0*signP y (t₂-t₁-β*(k:ℝ))) := by
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  let z₁ (m : ℕ) := rightSampleDisp g m t₁
  let z₂ (m : ℕ) := rightSampleDisp g m t₂
  let v₁ (m : ℕ) := g.step m*(z₁ m:ℝ)
  let v₂ (m : ℕ) := g.step m*(z₂ m:ℝ)
  let w (m : ℕ) := v₂ m-v₁ m-β*(k:ℝ)
  let z (m : ℕ) := z₂ m-z₁ m-(r m:ℤ)*k
  let ν := physicalLoopPrior μ β
  let R (m : ℕ) (s t : ℝ) := ratioP ν (continuousCyclicQuadratureWeight hβ K m)
    (fun y=>signP y s*signP y t)
  have hv₁ : Tendsto v₁ atTop (𝓝 t₁) :=
    (timeLimit g t₁).congr (fun m=>(rightSampleDisp_time g m t₁).symm)
  have hv₂ : Tendsto v₂ atTop (𝓝 t₂) :=
    (timeLimit g t₂).congr (fun m=>(rightSampleDisp_time g m t₂).symm)
  have hw : Tendsto w atTop (𝓝 (t₂-t₁-β*(k:ℝ))) := (hv₂.sub hv₁).sub_const _
  have hsc (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  have hqR (m : ℕ) : g.step m*(q m:ℝ)=β/2 := by
    rw [hsc m]
    simp only [r,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hz (m : ℕ) : g.step m*(z m:ℝ)=w m := by
    change g.step m*((z₂ m-z₁ m-(r m:ℤ)*k:ℤ):ℝ)=_
    rw [Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    dsimp only [w,v₁,v₂]
    rw [hsc m]
    ring
  have hEq : ∀ᶠ m in atTop,R m (v₁ m) (v₂ m)=R m 0 (w m) := by
    filter_upwards [hv₁.eventually (Ioo_mem_nhds (abs_lt.mp h₁).1 (abs_lt.mp h₁).2),
      hv₂.eventually (Ioo_mem_nhds (abs_lt.mp h₂).1 (abs_lt.mp h₂).2),
      hw.eventually (Ioo_mem_nhds (abs_lt.mp hΔ).1 (abs_lt.mp hΔ).2)] with m H₁ H₂ Hw
    let _ : NeZero (r m) := ⟨by dsimp [r,q]; omega⟩
    have hTags (j : ℤ) (hj : g.step m*(j:ℝ)∈Ioo (-(β/2)) (β/2)) :
        -(q m:ℤ)≤j ∧ j<(q m:ℤ) := by
      have hL : g.step m*(-(q m:ℝ))≤g.step m*(j:ℝ) := by
        rw [mul_neg,hqR]
        exact hj.1.le
      have hR : g.step m*(j:ℝ)<g.step m*(q m:ℝ) := by rw [hqR]; exact hj.2
      exact ⟨by exact_mod_cast (mul_le_mul_iff_right₀ (g.pos m)).mp hL,
        by exact_mod_cast (mul_lt_mul_iff_right₀ (g.pos m)).mp hR⟩
    have Hz : g.step m*(z m:ℝ)∈Ioo (-(β/2)) (β/2) := (hz m).symm ▸ Hw
    have hMod : project (r m) (z m)=project (r m) (z₂ m)-project (r m) (z₁ m) := by
      simp only [z,project,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
        zero_mul,sub_zero]
    have a := actual_continuous_bath_cyclic_sample_slide_by_length prior hΓ hβ (g.pos m) hp
      (r m) (q m) rfl (hsc m) (z₁ m) (z₂ m) (z m)
      (hTags _ H₁).1 (hTags _ H₁).2 (hTags _ H₂).1 (hTags _ H₂).2
      (hTags _ Hz).1 (hTags _ Hz).2 hMod
    change ratioP (physicalLoopPrior μ β)
      (fun y=>Real.exp (distinctCyclicAction (g.step m) K
        (fun i : Fin (r m+1)=>g.step m*((i.val:ℝ)-q m)) y))
      (fun y=>signP y (g.step m*(z₁ m:ℝ))*signP y (g.step m*(z₂ m:ℝ))) =
      ratioP (physicalLoopPrior μ β)
        (fun y=>Real.exp (distinctCyclicAction (g.step m) K
          (fun i : Fin (r m+1)=>g.step m*((i.val:ℝ)-q m)) y))
        (fun y=>signP y 0*signP y (w m))
    simpa only [hz m] using a
  exact tendsto_nhds_unique
    ((continuous_bath_moving_pair_limit prior hΓ hβ hC hB hBK
      hv₁ hv₂).congr' hEq)
    (continuous_bath_moving_pair_limit prior hΓ hβ hC hB hBK
      tendsto_const_nhds hw)
end SKCold
#print axioms SKCold.continuous_bath_moving_pair_limit
#print axioms SKCold.continuous_bath_centered_pair_translate_mod
end

-- SOURCE SKR102RatePLiteralCanonicalRing

noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped RealInnerProductSpace ENNReal
namespace SK
open SKCold SK.PhysicalRenewal.Mehl SKPressureContact ScalarCascade

private theorem periodic_continuous_of_closed_period {β : ℝ} (hb : 0<β)
    {c : ℝ→ℝ} (hp : Function.Periodic c β) (hc : ContinuousOn c (Icc 0 β)) :
    Continuous c := by
  have piece (m : ℤ) : ContinuousOn c (Icc ((m:ℝ)*β) ((m:ℝ)*β+β)) := by
    let f (x : ℝ) := x-(m:ℝ)*β
    have hf : Continuous f := continuous_id.sub continuous_const
    have hMap : MapsTo f (Icc ((m:ℝ)*β) ((m:ℝ)*β+β)) (Icc 0 β) := by
      intro x hx
      change 0≤x-(m:ℝ)*β ∧ x-(m:ℝ)*β≤β
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact (hc.comp hf.continuousOn hMap).congr (fun _ _=>(hp.sub_int_mul_eq m).symm)
  rw [continuous_iff_continuousAt]
  intro t
  let m : ℤ := ⌊t/β⌋
  let a : ℝ := (m:ℝ)*β
  have h0 : a≤t := (le_div_iff₀ hb).mp (Int.floor_le (t/β))
  have h1 : t<a+β := by
    have e := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one (t/β))
    dsimp only [a,m]
    linarith
  have l : ContinuousOn c (Icc (a-β) a) := by
    have q := piece (m-1)
    have e : (((m-1:ℤ):ℝ)*β)=a-β := by dsimp only [a]; push_cast; ring
    rw [e,sub_add_cancel] at q
    exact q
  have r : ContinuousOn c (Icc a (a+β)) := piece m
  have p := l.union_of_isClosed r isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by linarith : a-β≤a) (by linarith : a≤a+β)] at p
  exact p.continuousAt (Icc_mem_nhds (by linarith) h1)

private theorem canonical_centered_lag_periodic {β : ℝ} (hb : 0<β) :
    Function.Periodic (centeredPhysicalLag β) β := by
  intro s
  unfold centeredPhysicalLag
  rw [show (s+β)/β+1/2=s/β+1/2+(1:ℤ) by
    rw [add_div,div_self hb.ne']; push_cast; ring,Int.floor_add_intCast]
  push_cast
  ring

private theorem canonical_centered_lag_range {β : ℝ} (hb : 0<β) (t : ℝ) :
    centeredPhysicalLag β t∈Ico (-(β/2)) (β/2) := by
  let m : ℤ := ⌊t/β+1/2⌋
  have h1 := (le_div_iff₀ hb).mp (show (m:ℝ)-1/2≤t/β by
    linarith only [Int.floor_le (t/β+1/2)])
  have h2 := (div_lt_iff₀ hb).mp (show t/β<(m:ℝ)+1/2 by
    linarith only [Int.lt_floor_add_one (t/β+1/2)])
  change t-β*(m:ℝ)∈Ico (-(β/2)) (β/2)
  constructor <;> nlinarith only [h1,h2]

/-- The literal RateP Picard least circle is an even bounded continuous
periodic covariance. The evenness uses the actual periodic two-pin
translation, not an imposed parity projection or an annealed trial. -/
theorem original_literal_circle_true_periodic_even
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 0<Γ) (hb : 0<β) :
    let c := physicalCircleDepthSup prior hg β
    Continuous c ∧ Function.Periodic c β ∧ Function.Even c ∧
      (∀ t,0≤c t) ∧ (∀ t,|c t|≤1) := by
  let c := physicalCircleDepthSup prior hg β
  let C := physicalCircleLeast prior hg hb
  have e (s : ℝ) : c s=C.val s := by
    simp only [c,C,physicalCircleDepthSup,physicalCircleIterAt,dif_pos hb,physicalCircleLeast,depthSupBath]
  have hFixed (s : ℝ) : c s=freeResponse (physicalLoopPrior μ β) (β/2) c
      (fun y=>signP y 0*signP y (centeredPhysicalLag β s)) := by
    have h := (e s).trans (physicalCircleLeast_fixed prior hg hb s).symm
    change c s=freeResponse (physicalLoopPrior μ β) (β/2) C.val
      (fun y=>signP y 0*signP y (centeredPhysicalLag β s)) at h
    rwa [←funext e] at h
  have hp : Function.Periodic c β := by
    intro s
    rw [hFixed,hFixed,canonical_centered_lag_periodic hb s]
  have hc : Continuous c := periodic_continuous_of_closed_period hb hp
    (original_canonical_circle_normal_lag prior hg hb).cont
  have hB (s : ℝ) : |c s|≤1 := by rw [e]; exact C.property.2 s
  have hInside (s : ℝ) (hs : |s|<β/2) : c (-s)=c s := by
    have h0 : |(0:ℝ)|<β/2 := by simpa only [abs_zero] using half_pos hb
    have hs' : |-s|<β/2 := by rwa [abs_neg]
    have hslide := continuous_bath_centered_pair_translate_mod prior hg hb hc zero_le_one hB hp
      (t₁:=s) (t₂:=0) 0 hs h0 (by simpa only [Int.cast_zero,mul_zero,sub_zero,zero_sub] using hs')
    simp only [Int.cast_zero,mul_zero,sub_zero,zero_sub] at hslide
    rw [hFixed (-s),hFixed s,centeredPhysicalLag_eq hb hs',centeredPhysicalLag_eq hb hs,←hslide]
    congr 1
    funext y
    ring
  have he : Function.Even c := by
    intro t
    let s := centeredPhysicalLag β t
    let m : ℤ := ⌊t/β+1/2⌋
    have e0 : s=t-(m:ℝ)*β := by unfold s m centeredPhysicalLag; ring
    have e1 : c s=c t := by rw [e0,hp.sub_int_mul_eq]
    have e2 : c (-s)=c (-t) := by
      rw [e0,show -(t-(m:ℝ)*β)=-t+(m:ℝ)*β by ring]
      exact hp.int_mul m (-t)
    rw [←e1,←e2]
    have r := canonical_centered_lag_range hb t
    have rs : s∈Ico (-(β/2)) (β/2) := r
    rcases rs.1.eq_or_lt with h|h
    · rw [←h,neg_neg]
      have e3 := hp (-(β/2))
      rwa [show -(β/2)+β=β/2 by ring] at e3
    · exact hInside s (abs_lt.mpr ⟨h,rs.2⟩)
  exact ⟨hc,hp,he,physicalCircleDepthSup_nonneg prior hg β,hB⟩

private theorem original_ae_two_unit_pins_nonseam (β : ℝ) (hb : 0<β) :
    ∀ᵐ z ∂clock2, z.1∈Ioo (0:ℝ) 1 ∧ z.2∈Ioo (0:ℝ) 1 ∧
      β*(z.2-z.1)≠β/2 ∧ β*(z.2-z.1)≠ -(β/2) := by
  have hOpen : ∀ᵐ u ∂clock,u∈Ioo (0:ℝ) 1 := by
    have eq : clock=(volume : Measure ℝ).restrict (Ioo (0:ℝ) 1) := by
      unfold clock
      rw [restrict_Ioo_eq_restrict_Ioc]
    rw [eq]
    exact ae_restrict_mem measurableSet_Ioo
  have hMeas : MeasurableSet {z : ℝ×ℝ|z.1∈Ioo (0:ℝ) 1 ∧ z.2∈Ioo (0:ℝ) 1 ∧
      β*(z.2-z.1)≠β/2 ∧ β*(z.2-z.1)≠ -(β/2)} := by
    exact (measurable_fst measurableSet_Ioo).inter ((measurable_snd measurableSet_Ioo).inter
      ((measurableSet_eq_fun (measurable_const.mul (measurable_snd.sub measurable_fst))
        measurable_const).compl.inter
        (measurableSet_eq_fun (measurable_const.mul (measurable_snd.sub measurable_fst))
         measurable_const).compl))
  change ∀ᵐ z ∂clock.prod clock, _
  apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
  let _ : NullSingletonClass clock := by unfold clock; infer_instance
  filter_upwards [hOpen] with x hx
  filter_upwards [hOpen,clock.ae_ne (x+1/2),clock.ae_ne (x-1/2)] with y hy ha hbb
  refine ⟨hx,hy,?_ ,?_⟩
  · intro e
    apply ha
    have q : y-x=(1/2:ℝ) := mul_left_cancel₀ hb.ne' (by linarith only [e])
    linarith only [q]
  · intro e
    apply hbb
    have q : y-x= -(1/2:ℝ) := mul_left_cancel₀ hb.ne' (by linarith only [e])
    linarith only [q]

/-- The least true RateP circle, when expressed on the original
unit-time Hilbert space, is literally fixed by the original Marked
free-loop covariance at its own physical quadratic mark. The only
external input is the genuine finite chronological path-law push. -/
theorem original_literal_rateP_circle_marked_kernel
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 0<Γ) (hb : 0<β)
    (norm : OriginalFreeClockNormalization Γ β) :
    let c := physicalCircleDepthSup prior hg β
    ∃ D : Kern, r102CircleDyad β c =ᵐ[clock2] D ∧
      (fun z : ℝ×ℝ=>c |β*z.1-β*z.2|) =ᵐ[clock2] D ∧
      r102RingCov Γ β (ringField β 1 D) =ᵐ[clock2] D := by
  let c := physicalCircleDepthSup prior hg β
  obtain ⟨hc,hp,he,hn,hB⟩ := original_literal_circle_true_periodic_even prior hg hb
  have mem : MemLp (r102CircleDyad β c) 2 clock2 := MemLp.of_bound
    (r102_circle_dyad_meas hc.measurable).aestronglyMeasurable 1
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hB _)
  let D := mem.toLp _
  have hD : r102CircleDyad β c =ᵐ[clock2] D := mem.coeFn_toLp.symm
  have ec (t : ℝ) : c |t|=c t := by
    by_cases h : 0≤t
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      exact he t
  have hp' : Function.Periodic c β := hp
  refine ⟨D,hD,?_ ,?_⟩
  · exact hD.mono fun z h=>by
      change c |β*z.1-β*z.2|=D z
      rw [ec,←mul_sub]
      exact h
  have hf (s : ℝ) : c s=freeResponse (physicalLoopPrior μ β) (β/2) c
      (fun y=>signP y 0*signP y (centeredPhysicalLag β s)) := by
    let C := physicalCircleLeast prior hg hb
    have e : c=C.val := by
      funext t
      simp only [c,C,physicalCircleDepthSup,physicalCircleIterAt,dif_pos hb,physicalCircleLeast,depthSupBath]
    have p := (congrFun e s).trans (physicalCircleLeast_fixed prior hg hb s).symm
    change c s=freeResponse (physicalLoopPrior μ β) (β/2) C.val
      (fun y=>signP y 0*signP y (centeredPhysicalLag β s)) at p
    rwa [←e] at p
  filter_upwards [original_ae_two_unit_pins_nonseam β hb,hD] with z hz hd
  let a := β*z.1-β/2
  let b := β*z.2-β/2
  let t := b-a
  have ha : |a|<β/2 := by
    exact abs_lt.mpr ⟨by dsimp [a]; nlinarith [mul_pos hb hz.1.1],
      by dsimp [a]; nlinarith [(mul_lt_mul_iff_right₀ hb).mpr hz.1.2]⟩
  have hb' : |b|<β/2 := by
    exact abs_lt.mpr ⟨by dsimp [b]; nlinarith [mul_pos hb hz.2.1.1],
      by dsimp [b]; nlinarith [(mul_lt_mul_iff_right₀ hb).mpr hz.2.1.2]⟩
  have et : t=β*(z.2-z.1) := by unfold t a b; ring
  have tr : t∈Ioo (-β) β := by
    exact ⟨by dsimp [t]; linarith [(abs_lt.mp hb').1,(abs_lt.mp ha).2],
      by dsimp [t]; linarith [(abs_lt.mp hb').2,(abs_lt.mp ha).1]⟩
  obtain ⟨k,hδ⟩ : ∃ k : ℤ, |t-β*(k:ℝ)|<β/2 := by
    by_cases H : β/2<t
    · refine ⟨1,abs_lt.mpr ⟨?_,?_⟩⟩ <;> push_cast <;> linarith [tr.2]
    by_cases H' : t< -(β/2)
    · refine ⟨-1,abs_lt.mpr ⟨?_,?_⟩⟩ <;> push_cast <;> linarith [tr.1]
    have e₁ : t≠β/2 := by simpa only [et] using hz.2.2.1
    have e₂ : t≠ -(β/2) := by simpa only [et] using hz.2.2.2
    refine ⟨0,abs_lt.mpr ⟨?_,?_⟩⟩
    · simp only [Int.cast_zero,mul_zero,sub_zero]
      exact lt_of_le_of_ne (le_of_not_gt H') e₂.symm
    · simp only [Int.cast_zero,mul_zero,sub_zero]
      exact lt_of_le_of_ne (le_of_not_gt H) e₁
  rw [original_marked_stationary_pair_to_clock hb norm hc.measurable he hD
    (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self hz.2.1)]
  rw [original_centered_continuous_bath_pair_eq_RateP prior hg hb hc zero_le_one hB ha hb']
  rw [continuous_bath_centered_pair_translate_mod prior hg hb hc zero_le_one hB hp k ha hb' hδ]
  rw [←show c (t-β*(k:ℝ))=freeResponse (physicalLoopPrior μ β) (β/2) c
        (fun y=>signP y 0*signP y (t-β*(k:ℝ))) by
      simpa only [centeredPhysicalLag_eq hb hδ] using hf (t-β*(k:ℝ))]
  rw [show t-β*(k:ℝ)=t-(k:ℝ)*β by ring,hp'.sub_int_mul_eq k,et]
  rw [←hd]
  change c (β*(z.2-z.1))=c (β*(z.1-z.2))
  rw [show β*(z.2-z.1)= -(β*(z.1-z.2)) by ring]
  exact he _

/-- Fixed-temperature original base pressure/contact at the literal
strict RateP least ring, once one genuine attached original scalar
minimizer has top zero. No equality of diagonals, trial selection,
same-mark pressure, or original optimizer premise is imposed. -/
theorem pass13_zero_top_recovers_literal_rateP_base
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 0<Γ) {hb : 0<β}
    (norm : OriginalFreeClockNormalization Γ β)
    (hStrict : (∫ t in (0:ℝ)..β,physicalCircleDepthSup prior hg β t)<1)
    {N : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained} {j : ℕ} {w : GridSpace β}
    (hAt : physicalAt hg.le hb N ρ x j w)
    (hZero : ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ z : ↥Band,
      AdmissibleTop hb (x.1 (j,j)) α z ∧ z.val=0 ∧
        continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α=
          physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j)))) :
    let c := physicalCircleDepthSup prior hg β
    ∃ D : Kern, (fun y : ℝ×ℝ=>c |β*y.1-β*y.2|)=ᵐ[clock2] D ∧
      x.1 (j,j)=D ∧ D∈optimizerSet β (physicalF Γ β) 0 ∧
        ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) := by
  obtain ⟨C,hC,hRep,hFix⟩ := original_literal_rateP_circle_marked_kernel prior hg hb norm
  obtain ⟨hc,hp,he,hn,hB⟩ := original_literal_circle_true_periodic_even prior hg hb
  exact ⟨C,hRep,pass13_zero_top_identifies_strict_canonical_ring hg hAt hZero
    ⟨hc.measurable,1,hB⟩ hp he hn hC hFix hStrict⟩

end SK

#print axioms SK.original_literal_circle_true_periodic_even
#print axioms SK.original_literal_rateP_circle_marked_kernel
#print axioms SK.pass13_zero_top_recovers_literal_rateP_base
end

-- SOURCE SKR102OriginalNormalizedRatePAction

noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped RealInnerProductSpace ENNReal
namespace SK
open SKCold SK.PhysicalRenewal.Mehl

/-- Exact normalized free loop on the physical closed chronological
clock. The original Dyson and finite-coordinate RateP normalizations
are not independent hypotheses after this construction. -/
def originalReplayFreeClockNormalization {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) :
    OriginalFreeClockNormalization Γ β where
  path := one_historyAbsolutePath
  meas := one_historyAbsolutePath_meas
  map := free_one_map_absolutePath hg hb
  pairs := (free_one_absolutePath_pair_ae Γ β).mono fun _ h t _ u _=>h t u

/-- Fully unconditional clock normalization and covariance transport
for the actual original loop and arbitrary represented even marked
bath. In particular the same original physical action and two pins
are used before and after rescaling. -/
theorem original_exact_marked_stationary_pair_to_clock
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {c : ℝ→ℝ} (mc : Measurable c) (ec : Function.Even c)
    {D : Kern} (hD : r102CircleDyad β c =ᵐ[clock2] D)
    {a b : ℝ} (ha : a∈Icc (0:ℝ) 1) (hbb : b∈Icc (0:ℝ) 1) :
    r102RingCov Γ β (ringField β 1 D) (a,b)=
      freeResponse (physicalLoopPrior (originalCenteredClockMeasure Γ β) β) (β/2) c
        (fun y=>signP y (β*a-β/2)*signP y (β*b-β/2)) :=
  original_marked_stationary_pair_to_clock hb
    (originalReplayFreeClockNormalization hg hb) mc ec hD ha hbb

end SK

#print axioms SK.originalReplayFreeClockNormalization
#print axioms SK.original_exact_marked_stationary_pair_to_clock
end

-- SOURCE SKR102OriginalRatePAttachedBase

noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped RealInnerProductSpace ENNReal
namespace SK
open SKCold SKPressureContact ScalarCascade

/-- The *inner* base Wick comparison is unconditional at the exact
literal capped RateP least circle, including the endpoint. This does
not claim that this center attains the outer unmarked variational
pressure. Only the latter selection remains needed for the base. -/
theorem original_rateP_literal_capped_wick_contact
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 1<Γ) (hb : 0<β) (hCap : CappedPhysicalLine μ) :
    let c := physicalCircleDepthSup prior (zero_lt_one.trans hg) β
    ∃ D : Kern, (fun y : ℝ×ℝ=>c |β*y.1-β*y.2|)=ᵐ[clock2] D ∧
      ringFixed Γ β (ringField β 1 D) D ∧
      physicalF Γ β (ringField β 1 D)=ringFree Γ β (ringField β 1 D) := by
  let hΓ : 0<Γ := zero_lt_one.trans hg
  let c := physicalCircleDepthSup prior hΓ β
  have hNorm := originalReplayFreeClockNormalization hΓ.le hb
  obtain ⟨D,hD,hRep,hFix⟩ := original_literal_rateP_circle_marked_kernel prior hΓ hb hNorm
  obtain ⟨_,hp,_,hn,_⟩ := original_literal_circle_true_periodic_even prior hΓ hb
  obtain ⟨_,_,_,_,_,_,_,hCircle,_,_,_⟩ := (original_capped_canonical_cold_at prior hg hCap).canonical
  have hs : (∫ t in (0:ℝ)..β,c t)<1 := by
    dsimp only [c]
    rw [original_canonical_circle_ordinary_mass prior hΓ hb]
    exact hCircle β hb
  let χ := ∫ t in (0:ℝ)..β,c t
  let d := χ/β
  have d0 : 0≤d := div_nonneg (intervalIntegral.integral_nonneg hb.le (fun t _=>hn t)) hb.le
  have he : β*d=χ := by dsimp only [d]; field_simp
  have hPos : ∀ᵐ y ∂clock2,0≤ringField β 1 D y := by
    filter_upwards [hD,Lp.coeFn_smul (2*circleScale β 1) D] with y hA hB
    change ringField β 1 D y=(2*circleScale β 1)*D y at hB
    rw [hB,←hA]
    exact mul_nonneg (by unfold circleScale; positivity) (hn _)
  have e : r102RingCov Γ β (ringField β 1 D) =ᵐ[clock2] r102CircleDyad β c := hFix.trans hD.symm
  have hd : β*d<1 := by rw [he]; exact hs
  refine ⟨D,hRep,actual_ringFixed_of_covariance_ae hΓ.le hb _ _ hFix.symm,
    ProjectedOverlap.actual_corrected_strict_ferromagnetic hΓ hb _ hPos d0 hd ?_ ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod e] with x h
    rw [integral_congr_ae h]
    apply le_of_eq
    apply mul_left_cancel₀ hb.ne'
    exact (r102_circle_row_mass hb hp x).trans he.symm
  · have s := (Measure.measurePreserving_swap (μ:=clock) (ν:=clock)).quasiMeasurePreserving.ae_eq_comp e
    filter_upwards [Measure.ae_ae_of_ae_prod s] with y h
    have h' : (fun x=>r102RingCov Γ β (ringField β 1 D) (x,y)) =ᵐ[clock]
        (fun x=>r102CircleDyad β c (x,y)) := h
    rw [integral_congr_ae h']
    apply le_of_eq
    apply mul_left_cancel₀ hb.ne'
    exact (r102_circle_col_mass hb hp y).trans he.symm

/-- At either capped field (strict or endpoint), one genuinely attached
zero-top scalar contact gives the exact original base pressure and true
optimizer at the physical RateP least diagonal. Fixed β throughout.
The remaining input is the actual zero-top selection, not a missing
coordinate or measure identification. -/
theorem original_rateP_base_at_capped_field_of_attached_zero_top
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 1<Γ) (hCap : CappedPhysicalLine μ) {hb : 0<β}
    {N : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained} {j : ℕ} {w : GridSpace β}
    (hAt : physicalAt (zero_lt_one.trans hg).le hb N ρ x j w)
    (hZero : ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ z : ↥Band,
      AdmissibleTop hb (x.1 (j,j)) α z ∧ z.val=0 ∧
        continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α=
          physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j)))) :
    let c := physicalCircleDepthSup prior (zero_lt_one.trans hg) β
    ∃ D : Kern, (fun y : ℝ×ℝ=>c |β*y.1-β*y.2|)=ᵐ[clock2] D ∧
      x.1 (j,j)=D ∧ D∈optimizerSet β (physicalF Γ β) 0 ∧
        ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) := by
  let hΓ : 0<Γ := zero_lt_one.trans hg
  obtain ⟨_,_,_,_,_,_,_,hCircle,_,_,_⟩ := (original_capped_canonical_cold_at prior hg hCap).canonical
  have hs : (∫ t in (0:ℝ)..β,physicalCircleDepthSup prior hΓ β t)<1 := by
    rw [original_canonical_circle_ordinary_mass prior hΓ hb]
    exact hCircle β hb
  exact pass13_zero_top_recovers_literal_rateP_base prior hΓ
    (originalReplayFreeClockNormalization hΓ.le hb) hs hAt hZero

end SK

#print axioms SK.original_rateP_base_at_capped_field_of_attached_zero_top
#print axioms SK.original_rateP_literal_capped_wick_contact
end
