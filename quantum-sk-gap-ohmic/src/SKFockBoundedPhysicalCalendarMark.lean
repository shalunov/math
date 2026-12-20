module

public import SKFockBoundedPhysicalMultiplier
public import SKOriginalCalendarClosedTrace
public import SKFockOriginalExteriorOrderedTrace
public import SKOriginalExactCircleMatching
public import SKOriginalCommonRingGaussian
public import SKFockCalendarProductDensity
public import SKOriginalCommonRatePRing

@[expose] public section



-- SOURCE SEGMENT SKFockMarkedCalendarExterior


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open Set Filter Finset MeasureTheory
open scoped InnerProductSpace ENNReal lp

variable {J : Type*} [Fintype J]

private theorem exterior_spinAfter_even (s : Bool) {n : ℕ} (h : Even n) : spinAfter s n=s := by
  obtain ⟨m,hm⟩ := h
  rw [show n=2*m by omega,spinAfter_two_mul]

theorem original_calendar_occupation_matrix_exterior {Ω : J→ℝ}
    (hΩ : ∀ j,0<Ω j) (Γ : ℝ) (g : J→ℝ) (s : Bool)
    (d : ℕ→{t : ℝ // 0<t}) (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J)
    (M : Bool→FiniteBathSpatial J→L[ℝ] FiniteBathSpatial J)
    (hY : ∀ r z,Y (originalSpinPlace r z)=originalSpinPlace r (U.symm (M r (U z))))
    (u : FiniteBathFock J) (n : ℕ) :
    ⟪originalSpinPlace s u,Y (originalCalendarWord Ω g hΩ Γ d (originalSpinPlace s u) n)⟫_ℝ =
      if Even n then
        (Γ^n*Real.exp ((∑ i∈range (n+1),(d i:ℝ))*zeroPoint Ω)) *
          ⟪U u,M s (physicalCalendarWord Ω g hΩ s d (U u) n)⟫_ℝ
      else 0 := by
  rw [original_calendar_action hΩ Γ g s d U hU,map_smul,hY,real_inner_smul_right,
    originalSpinPlace_inner,U.apply_symm_apply]
  by_cases h : Even n
  · rw [if_pos h,exterior_spinAfter_even s h,if_pos rfl,←U.inner_map_map u,U.apply_symm_apply]
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [if_neg h,spinAfter_odd s ho]
    cases s <;> simp

/-- Exact physical closed calendar trace with a bounded measurable
exterior multiplier, attached at its actual start/end spatial endpoint.
No minoration or sign change replaces the literal inserted function. -/
theorem original_calendar_exterior_physical_trace_succ {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ) (s : Bool)
    (d : ℕ→{t : ℝ // 0<t}) (a : J→ℝ) (ha : ∀j,0<a j) (n : ℕ)
    (hcut : ∀ j i, i≤n+1 → a j≤diagRate (Ω j) (d i)/8)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J)
    (q : Bool→(J→ℝ)→ℝ) (hq : ∀r,Measurable (q r))
    (C : ℝ) (hC : 0≤C) (hQ : ∀ r x,|q r x|≤C)
    (hY : ∀ r z,Y (originalSpinPlace r z)=originalSpinPlace r
      (U.symm (boundedCoordinateMul (q r) (hq r) C hC (hQ r) (U z)))) :
    (∑' k : J→ℕ, ⟪originalSpinPlace s (lp.single 2 k 1),Y
      (originalCalendarWord Ω g hΩ Γ d (originalSpinPlace s (lp.single 2 k 1)) (n+1))⟫_ℝ) =
      if Even (n+1) then
        (Γ^(n+1)*Real.exp ((∑ i∈range (n+1+1), (d i : ℝ))*zeroPoint Ω)) *
          ∫ x,∫ y,(q s y*finiteDrivenKernel Ω
            (physicalSpinForce Ω g (spinAfter s (n+1))) (d (n+1)) y x) *
            (physicalCalendarKernel hΩ g s d a ha n
              (fun j i hi => hcut j i (hi.trans (Nat.le_succ n)))).value x y
      else 0 := by
  let M (r : Bool) : FiniteBathSpatial J→L[ℝ] FiniteBathSpatial J :=
    boundedCoordinateMul (q r) (hq r) C hC (hQ r)
  simp_rw [original_calendar_occupation_matrix_exterior hΩ Γ g s d U hU Y M hY]
  split
  · rw [tsum_mul_left]
    let b : HilbertBasis (J→ℕ) ℝ (FiniteBathSpatial J) := HilbertBasis.ofRepr U.symm
    let k := finiteDrivenBoundedPhysical hΩ (d (n+1)).property
      (physicalSpinForce Ω g (spinAfter s (n+1))) a (fun j => hcut j (n+1) le_rfl)
    let l := physicalCalendarKernel hΩ g s d a ha n (fun j i hi => hcut j i (hi.trans (Nat.le_succ n)))
    let K := k.leftMulMark (gaussianCalendarWeight_nonneg a) (q s) (hq s) C hC (hQ s)
    have hb (k : J→ℕ) : b k=U (lp.single 2 k 1) := by
      refine (b.repr_symm_single k).symm.trans ?_
      change U.symm.symm (lp.single 2 k 1)=_
      rw [LinearIsometryEquiv.symm_symm]
    have h := BoundedPhysicalKernel.closed_physical_pair_trace (gaussianCalendarWeight_meas a)
      (gaussianCalendarWeight_memLp a ha) b K l
    have hl (u : FiniteBathSpatial J) :
        (l.toPhysical (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator u =
          physicalCalendarWord Ω g hΩ s d u n :=
      physical_calendar_kernel_action hΩ g s d a ha n
        (fun j i hi => hcut j i (hi.trans (Nat.le_succ n))) u
    have hk :
        (K.toPhysical (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator =
          (M s).comp
            (k.toPhysical (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator :=
      bounded_physical_left_mul_mark_operator (gaussianCalendarWeight_nonneg a)
        (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha) k (q s) (hq s) C hC (hQ s)
    have hword (u : FiniteBathSpatial J) :
        (k.toPhysical (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator
          (physicalCalendarWord Ω g hΩ s d u n) =
          physicalCalendarWord Ω g hΩ s d u (n+1) := by
      have he : (k.toPhysical (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator =
          finiteDrivenHeatOp hΩ (d (n+1)).property
            (physicalSpinForce Ω g (spinAfter s (n+1))) := by
        apply ContinuousLinearMap.ext
        intro v
        apply Lp.ext
        have h₁ := (k.toPhysical (gaussianCalendarWeight_meas a)
          (gaussianCalendarWeight_memLp a ha)).operator_ae v
        have h₂ := (finiteDrivenL2Kernel hΩ (d (n+1)).property
          (physicalSpinForce Ω g (spinAfter s (n+1)))).operator_ae v
        filter_upwards [h₁,h₂] with x hx hy
        unfold finiteDrivenHeatOp
        rw [hx,hy]
        rfl
      rw [he,physicalCalendarWord]
    simp_rw [hk,ContinuousLinearMap.comp_apply,hb,hl,hword] at h
    exact congrArg (fun t => (Γ^(n+1)*Real.exp ((∑ i∈range (n+1+1),(d i:ℝ))*zeroPoint Ω))*t) h
  · rw [tsum_zero]

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_calendar_occupation_matrix_exterior
#print axioms SK.PhysicalRenewal.Mehl.original_calendar_exterior_physical_trace_succ


-- SOURCE SEGMENT SKFockExteriorSimplex


noncomputable section
open Set Filter MeasureTheory Finset
open scoped InnerProductSpace Topology ENNReal

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem original_exterior_gap_basis_summable {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) (hY : ‖Y‖≤1)
    (n : ℕ) (d : Fin (n+1)→ℝ) (hd : ∀i,0<d i) :
    Summable (fun q : SKFock.Index J => ⟪originalOccupationBasis q,
      Y (originalGapWord hΩ Γ g (originalOccupationBasis q) n d)⟫_ℝ) := by
  have h := originalGapWord_exterior_mark_absolute hΩ Γ g originalOccupationBasis Y hY n d hd
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hg := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hn)
  apply Summable.of_norm
  simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_ofReal (abs_nonneg _),Real.norm_eq_abs] using hg

/-- Even for an arbitrary bounded measurable coordinate multiplier,
we can use the exact absolute jump simplex: the individual Hilbert
basis tests are continuous, and their finite partial sums have the
verified uniform positive-face bound. No continuity of q is assumed. -/
theorem original_exterior_gap_integral_absolute_simplex {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) (hY : ‖Y‖≤1)
    (n : ℕ) {β : ℝ} (hβ : 0<β) :
    gapCalendarIntegral n β (originalExteriorGapTrace hΩ Γ g Y n) =
      ∫ a in strictAbsoluteCalendar n β,
        originalExteriorGapTrace hΩ Γ g Y n (absoluteCalendarGaps n β a) := by
  let b : HilbertBasis (SKFock.Index J) ℝ (SKFock.Fock J) := originalOccupationBasis
  let f (q : SKFock.Index J) (d : Fin (n+1)→ℝ) :=
    ⟪b q,Y (originalGapWord hΩ Γ g (b q) n d)⟫_ℝ
  let F (s : Finset (SKFock.Index J)) (d : Fin (n+1)→ℝ) := ∑ q∈s,f q d
  let M := originalWordTraceCeiling Ω g β*((n:ℝ)+1)^Fintype.card J*|Γ|^n
  let A := strictAbsoluteCalendar n β
  let ν := (volume : Measure (Fin n→ℝ)).restrict A
  have hM : 0≤M := by
    unfold M
    exact mul_nonneg (mul_nonneg (originalWordTraceCeiling_nonneg hΩ g hβ)
      (pow_nonneg (by positivity) _)) (pow_nonneg (abs_nonneg _) _)
  have hfc (q : SKFock.Index J) : Continuous (f q) :=
    ((innerSL ℝ (b q)).comp Y).continuous.comp (originalGapWord_continuous hΩ Γ g (b q) n)
  have hFc (s : Finset (SKFock.Index J)) : Continuous (F s) :=
    continuous_finsetSum s (fun q _=>hfc q)
  have hFB (s : Finset (SKFock.Index J)) (d : Fin (n+1)→ℝ)
      (hd : ∀i,0<d i) (hs : (∑ i,d i)=β) : ‖F s d‖≤M := by
    apply finite_clock_sum_norm_le s f hM
    simpa only [f,b,M,hs] using originalGapWord_exterior_mark_absolute hΩ Γ g
      originalOccupationBasis Y hY n d hd
  have hT (d : Fin (n+1)→ℝ) (hd : ∀i,0<d i) :
      Tendsto (fun s=>F s d) atTop (𝓝 (originalExteriorGapTrace hΩ Γ g Y n d)) :=
    (original_exterior_gap_basis_summable hΩ Γ g Y hY n d hd).hasSum
  have H₁ := gapCalendarIntegral_tendsto n hβ hM F
    (originalExteriorGapTrace hΩ Γ g Y n) hFc hFB (fun d hd _=>hT d hd)
  have hCm : Continuous (fun a : Fin n→ℝ => absoluteCalendarGaps n β a) :=
    (absoluteCalendarGaps_continuous n).comp (continuous_const.prodMk continuous_id)
  have hAE : ∀ᵐ a ∂ν,a∈A := ae_restrict_mem (strictAbsoluteCalendar_measurable n β)
  let hFinite : IsFiniteMeasure ν := by
    apply isFiniteMeasure_restrict.mpr
    rw [strictAbsoluteCalendar_measure n hβ.le]
    exact ENNReal.ofReal_ne_top
  have H₂ := tendsto_integral_filter_of_dominated_convergence (fun _ : Fin n→ℝ => M)
    (Eventually.of_forall fun s => ((hFc s).comp hCm).aestronglyMeasurable)
    (Eventually.of_forall fun s=>hAE.mono fun a ha=>hFB s _
      (absoluteCalendarGaps_pos n hβ ha) (absoluteCalendarGaps_total n β a))
    (integrable_const M : Integrable (fun _ : Fin n→ℝ => M) ν)
    (hAE.mono fun a ha=>hT _ (absoluteCalendarGaps_pos n hβ ha))
  have he (s : Finset (SKFock.Index J)) : gapCalendarIntegral n β (F s) =
      ∫ a,F s (absoluteCalendarGaps n β a) ∂ν :=
    gapCalendarIntegral_eq_absolute_simplex n hβ.le (hFc s)
  have hFun : (fun s=>gapCalendarIntegral n β (F s)) =
      (fun s=>∫ a,F s (absoluteCalendarGaps n β a) ∂ν) := funext he
  rw [hFun] at H₁
  exact tendsto_nhds_unique H₁ H₂

#print axioms original_exterior_gap_integral_absolute_simplex
end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKFockMarkedExteriorCoefficient


noncomputable section
open Set Filter MeasureTheory Finset
open scoped InnerProductSpace Topology ENNReal NNReal lp

namespace SK.PhysicalRenewal.Mehl
open BoundedPhysicalKernel

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem finite_driven_multimode_convolution {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    {s t : ℝ} (hs : 0<s) (ht : 0<t) (f : J→ℝ) (x y : J→ℝ) :
    (∫ z,finiteDrivenKernel Ω f s x z*finiteDrivenKernel Ω f t z y) =
      finiteDrivenKernel Ω f (s+t) x y := by
  unfold finiteDrivenKernel
  simp_rw [←Finset.prod_mul_distrib]
  let R (j : J) (z : ℝ) :=
    drivenKernel (Ω j) s (f j) (x j) z*drivenKernel (Ω j) t (f j) z (y j)
  change (∫ z : J→ℝ,∏ j,R j (z j))=_
  rw [integral_fintype_prod_volume_eq_prod (𝕜:=ℝ) (ι:=J) (E:=fun _=>ℝ) R]
  apply Finset.prod_congr rfl
  intro j _
  exact drivenKernel_convolution (hΩ j) hs ht (f j) (x j) (y j)

omit [DecidableEq J] in
private theorem marked_composed_diagonal {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X→ℝ} (hw : ∀x,0≤w x) (hm : Measurable w)
    (hl : MemLp w 2 μ) [SFinite μ] (k l : BoundedPhysicalKernel w)
    (q : X→ℝ) (hq : Measurable q) (C : ℝ) (hC : 0≤C) (hQ : ∀x,|q x|≤C) (x : X) :
    (comp hw hm hl (k.leftMulMark hw q hq C hC hQ) l).value x x =
      q x*(comp hw hm hl k l).value x x := by
  change (∫ y,(q x*k.value x y)*l.value y x ∂μ)=q x*(∫ y,k.value x y*l.value y x ∂μ)
  simp_rw [mul_assoc,integral_const_mul]

omit [DecidableEq J] in
theorem original_calendar_exterior_physical_trace_zero {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ) (s : Bool)
    (d : ℕ→{t : ℝ // 0<t})
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J)
    (q : Bool→(J→ℝ)→ℝ) (hq : ∀r,Measurable (q r))
    (C : ℝ) (hC : 0≤C) (hQ : ∀r x,|q r x|≤C)
    (hY : ∀ r z,Y (originalSpinPlace r z)=originalSpinPlace r
      (U.symm (boundedCoordinateMul (q r) (hq r) C hC (hQ r) (U z)))) :
    (∑' k : J→ℕ, ⟪originalSpinPlace s (lp.single 2 k 1),Y
      (originalCalendarWord Ω g hΩ Γ d (originalSpinPlace s (lp.single 2 k 1)) 0)⟫_ℝ) =
      Real.exp ((d 0:ℝ)*zeroPoint Ω) *
        ∫ x,q s x*finiteDrivenKernel Ω (physicalSpinForce Ω g s) (d 0) x x := by
  let M (r : Bool) : FiniteBathSpatial J→L[ℝ] FiniteBathSpatial J :=
    boundedCoordinateMul (q r) (hq r) C hC (hQ r)
  simp_rw [original_calendar_occupation_matrix_exterior hΩ Γ g s d U hU Y M hY]
  simp only [if_pos (show Even (0:ℕ) from ⟨0,rfl⟩),pow_zero,one_mul,Nat.zero_add,Finset.sum_range_one]
  rw [tsum_mul_left]
  let t : ℝ := d 0/2
  have ht : 0<t := div_pos (d 0).property (by norm_num)
  have htt : t+t=(d 0:ℝ) := by unfold t; ring
  let a (j : J) := diagRate (Ω j) t/8
  have ha (j : J) : 0<a j := div_pos (diagRate_pos (hΩ j) ht) (by norm_num)
  let k := finiteDrivenBoundedPhysical hΩ ht (physicalSpinForce Ω g s) a (fun _=>le_rfl)
  let K := k.leftMulMark (gaussianCalendarWeight_nonneg a) (q s) (hq s) C hC (hQ s)
  let hW := gaussianCalendarWeight_memLp a ha
  let hm := gaussianCalendarWeight_meas a
  let hw := gaussianCalendarWeight_nonneg a
  let L := comp hw hm hW k k
  have hl (x y : J→ℝ) : L.value x y =
      finiteDrivenKernel Ω (physicalSpinForce Ω g s) (d 0) x y := by
    change (∫ z,finiteDrivenKernel Ω (physicalSpinForce Ω g s) t x z*
      finiteDrivenKernel Ω (physicalSpinForce Ω g s) t z y)=_
    rw [finite_driven_multimode_convolution hΩ ht ht,htt]
  have hl' : (L.toPhysical hm hW).operator =
      finiteDrivenHeatOp hΩ (d 0).property (physicalSpinForce Ω g s) := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    have h₁ := (L.toPhysical hm hW).operator_ae u
    have h₂ := (finiteDrivenL2Kernel hΩ (d 0).property (physicalSpinForce Ω g s)).operator_ae u
    filter_upwards [h₁,h₂] with x hx hy
    unfold finiteDrivenHeatOp
    rw [hx,hy]
    change (∫ y,L.value x y*u y)=
      ∫ y,finiteDrivenKernel Ω (physicalSpinForce Ω g s) (d 0) x y*u y
    simp_rw [hl]
  have hb := BoundedPhysicalKernel.physical_operator_comp hw hm hW k k
  have hk : (K.toPhysical hm hW).operator = (M s).comp (k.toPhysical hm hW).operator :=
    bounded_physical_left_mul_mark_operator hw hm hW k (q s) (hq s) C hC (hQ s)
  let b : HilbertBasis (J→ℕ) ℝ (FiniteBathSpatial J) := HilbertBasis.ofRepr U.symm
  have hb' (i : J→ℕ) : b i=U (lp.single 2 i 1) := by
    refine (b.repr_symm_single i).symm.trans ?_
    change U.symm.symm (lp.single 2 i 1)=_
    rw [LinearIsometryEquiv.symm_symm]
  have htr := BoundedPhysicalKernel.closed_physical_pair_trace hm hW b K k
  have hop (u : FiniteBathSpatial J) :
      (K.toPhysical hm hW).operator ((k.toPhysical hm hW).operator u) =
        M s (finiteDrivenHeatOp hΩ (d 0).property (physicalSpinForce Ω g s) u) := by
    have hRR : ((k.toPhysical hm hW).operator).comp (k.toPhysical hm hW).operator =
        finiteDrivenHeatOp hΩ (d 0).property (physicalSpinForce Ω g s) := hb.symm.trans hl'
    rw [hk,ContinuousLinearMap.comp_apply,←DFunLike.congr_fun hRR u]
    rfl
  have hpair := BoundedPhysicalKernel.physical_closed_pair_eq_composed_diagonal hw hm hW K k
  have hD (x : J→ℝ) : (comp hw hm hW K k).value x x =
      q s x*finiteDrivenKernel Ω (physicalSpinForce Ω g s) (d 0) x x := by
    rw [show K=k.leftMulMark hw (q s) (hq s) C hC (hQ s) from rfl,
      marked_composed_diagonal hw hm hW k k (q s) (hq s) C hC (hQ s),←hl]
  simp_rw [hD] at hpair
  rw [hpair] at htr
  simp_rw [hb',hop] at htr
  exact congrArg (fun v=>Real.exp ((d 0:ℝ)*zeroPoint Ω)*v) htr

omit [DecidableEq J] in
theorem original_calendar_exterior_physical_trace_diag {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ) (s : Bool)
    (d : ℕ→{t : ℝ // 0<t}) (a : J→ℝ) (ha : ∀ j,0<a j) (n : ℕ)
    (hcut : ∀ j i,i≤n→a j≤diagRate (Ω j) (d i)/8)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J)
    (q : Bool→(J→ℝ)→ℝ) (hq : ∀r,Measurable (q r))
    (C : ℝ) (hC : 0≤C) (hQ : ∀r x,|q r x|≤C)
    (hY : ∀ r z,Y (originalSpinPlace r z)=originalSpinPlace r
      (U.symm (boundedCoordinateMul (q r) (hq r) C hC (hQ r) (U z)))) :
    (∑' k : J→ℕ, ⟪originalSpinPlace s (lp.single 2 k 1),Y
      (originalCalendarWord Ω g hΩ Γ d (originalSpinPlace s (lp.single 2 k 1)) n)⟫_ℝ) =
      if Even n then
        (Γ^n*Real.exp (orderedClockSum (fun i=>d i) n*zeroPoint Ω)) *
          ∫ x,q s x*(physicalCalendarKernel hΩ g s d a ha n hcut).value x x
      else 0 := by
  cases n with
  | zero =>
    rw [original_calendar_exterior_physical_trace_zero hΩ Γ g s d U hU Y q hq C hC hQ hY]
    simp only [if_pos (show Even (0:ℕ) from ⟨0,rfl⟩),pow_zero,one_mul,orderedClockSum,Nat.zero_add,
      Finset.sum_range_one,physicalCalendarKernel,finiteDrivenBoundedPhysical]
  | succ n =>
    rw [original_calendar_exterior_physical_trace_succ hΩ Γ g s d a ha n hcut U hU Y q hq C hC hQ hY]
    by_cases h : Even (n+1)
    · rw [if_pos h,if_pos h]
      let hw := gaussianCalendarWeight_nonneg a
      let hm := gaussianCalendarWeight_meas a
      let hW := gaussianCalendarWeight_memLp a ha
      let k := finiteDrivenBoundedPhysical hΩ (d (n+1)).property
        (physicalSpinForce Ω g (spinAfter s (n+1))) a (fun j=>hcut j (n+1) le_rfl)
      let l := physicalCalendarKernel hΩ g s d a ha n
        (fun j i hi=>hcut j i (hi.trans (Nat.le_succ n)))
      let K := k.leftMulMark hw (q s) (hq s) C hC (hQ s)
      have hh := physical_closed_pair_eq_composed_diagonal hw hm hW K l
      have hv (x : J→ℝ) : (comp hw hm hW K l).value x x =
          q s x*(physicalCalendarKernel hΩ g s d a ha (n+1) hcut).value x x := by
        exact marked_composed_diagonal hw hm hW k l (q s) (hq s) C hC (hQ s) x
      simp_rw [hv] at hh
      exact congrArg (fun v=>(Γ^(n+1)*Real.exp (orderedClockSum (fun i=>d i) (n+1)*zeroPoint Ω))*v) hh
    · rw [if_neg h,if_neg h]

#print axioms original_calendar_exterior_physical_trace_zero
#print axioms original_calendar_exterior_physical_trace_diag

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKFockRootedCalendarMarginal


noncomputable section
open Set Filter Finset MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace SK.PhysicalRenewal.Mehl
open BoundedPhysicalKernel

/-- The actual closed rooted word retains its genuine initial/final
coordinate. Only the remaining physical vertices are integrated out. -/
theorem literalOpenSample_closed_root {X : Type*} [MeasureSpace X]
    {w : X→ℝ} (κ : ℕ→BoundedPhysicalKernel w) (n : ℕ)
    (z : Fin n→X) (x : X) :
    literalOpenSample κ n z x x =
      ∏ i : Fin (n+1),(κ i).value
        ((Fin.cons x z : Fin (n+1)→X) (finRotate (n+1) i)) ((Fin.cons x z : Fin (n+1)→X) i) := by
  have hBefore (i : Fin (n+1)) :
      (Fin.cons x (Fin.snoc z x) : Fin (n+2)→X) i.castSucc =
        (Fin.cons x z : Fin (n+1)→X) i := by
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · simp only [Fin.castSucc_succ,Fin.cons_succ,Fin.snoc_castSucc]
  unfold literalOpenSample
  change (∏ i : Fin (n+1), (κ i).value
    ((Fin.cons x (Fin.snoc z x) : Fin (n+2)→X) i.succ)
    ((Fin.cons x (Fin.snoc z x) : Fin (n+2)→X) i.castSucc)) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [hBefore]
  congr 1
  by_cases hi : i=Fin.last n
  · subst i
    simp only [Fin.succ_last,finRotate_last,Fin.cons_last,Fin.snoc_last,Fin.cons_zero]
  · have he : (finRotate (n+1) i).castSucc=i.succ := by
      apply Fin.ext
      exact coe_finRotate_of_ne_last hi
    rw [←he,hBefore]

private theorem rootEnvelope_measurable (a : ℝ) : Measurable (scalarCalendarWeight a) := by
  unfold scalarCalendarWeight
  fun_prop

private theorem rootEnvelope_memLp {a : ℝ} (ha : 0<a) :
    MemLp (scalarCalendarWeight a) 2 volume := by
  apply (memLp_two_iff_integrable_sq (rootEnvelope_measurable a).aestronglyMeasurable).mpr
  have he (x : ℝ) : scalarCalendarWeight a x^2 = Real.exp (-(a+a)*x^2) := by
    unfold scalarCalendarWeight
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact integrable_exp_neg_mul_sq (add_pos ha ha)

private def rootedLabel {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f a : ℝ)
    (ha : a≤diagRate Ω t/8) : BoundedPhysicalKernel (scalarCalendarWeight a) where
  value := drivenKernel Ω t f
  jointly := by unfold drivenKernel kernel exponent; fun_prop
  bound := drivenCycleGaussianPrefactor Ω t f
  nonneg := drivenCycleGaussianPrefactor_nonneg f
  dom x y := by
    have hp : 0≤drivenKernel Ω t f x y := by
      unfold drivenKernel
      exact mul_nonneg (Real.exp_pos _).le (kernel_pos hΩ ht _ _).le
    rw [abs_of_nonneg hp]
    refine (driven_mehler_two_sided_weight hΩ ht f x y).trans ?_
    have hE (z : ℝ) : Real.exp (-(diagRate Ω t/8)*z^2)≤scalarCalendarWeight a z :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg z))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hE x) (drivenCycleGaussianPrefactor_nonneg f))
      (hE y) (Real.exp_pos _).le
      (mul_nonneg (drivenCycleGaussianPrefactor_nonneg f) (Real.exp_pos _).le)

private def rootedCalendarLabel {Ω : ℝ} (hΩ : 0<Ω) (d : ℕ→{t : ℝ // 0<t})
    (f : ℕ→ℝ) (a : ℝ) (n : ℕ) (hcut : ∀ i,i≤n→a≤diagRate Ω (d i)/8) :
    ℕ→BoundedPhysicalKernel (scalarCalendarWeight a) :=
  fun i => if hi : i≤n then rootedLabel hΩ (d i).property (f i) a (hcut i hi)
    else rootedLabel hΩ (d 0).property (f 0) a (hcut 0 (Nat.zero_le n))

private theorem rootedCalendarLabel_value {Ω : ℝ} (hΩ : 0<Ω) (d : ℕ→{t : ℝ // 0<t})
    (f : ℕ→ℝ) (a : ℝ) (n : ℕ) (hcut : ∀ i,i≤n→a≤diagRate Ω (d i)/8)
    (i : ℕ) (hi : i≤n) (x y : ℝ) :
    (rootedCalendarLabel hΩ d f a n hcut i).value x y=drivenKernel Ω (d i) (f i) x y := by
  simp only [rootedCalendarLabel,dif_pos hi,rootedLabel]

private theorem rootedCalendarLabel_chain {Ω : ℝ} (hΩ : 0<Ω) (d : ℕ→{t : ℝ // 0<t})
    (f : ℕ→ℝ) {a : ℝ} (ha : 0<a) (n : ℕ)
    (hcut : ∀ i,i≤n→a≤diagRate Ω (d i)/8) (k : ℕ) (hk : k≤n) (x y : ℝ) :
    (chain (fun _ => (Real.exp_pos _).le) (rootEnvelope_measurable a) (rootEnvelope_memLp ha)
      (rootedCalendarLabel hΩ d f a n hcut) k).value x y =
        scalarDrivenCalendarWord Ω (fun i=>(d i:ℝ)) f k x y := by
  induction k generalizing x y with
  | zero => exact rootedCalendarLabel_value hΩ d f a n hcut 0 (Nat.zero_le n) x y
  | succ k ih =>
    change (∫ z,(rootedCalendarLabel hΩ d f a n hcut (k+1)).value x z *
      (chain (fun _ => (Real.exp_pos _).le) (rootEnvelope_measurable a) (rootEnvelope_memLp ha)
        (rootedCalendarLabel hΩ d f a n hcut) k).value z y)=_
    simp_rw [rootedCalendarLabel_value hΩ d f a n hcut (k+1) hk,ih (by omega)]
    rfl

private theorem scalarWord_symm_factor {Ω t f : ℝ} (x y : ℝ) :
    drivenKernel Ω t f x y=drivenKernel Ω t f y x := by
  unfold drivenKernel
  rw [kernel_symm]

def scalarPhysicalRootDiagonal (Ω : ℝ) (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  scalarDrivenCalendarWord Ω (fun i=>d i) f n x x

/-- Scalar marginal before normalization: the physical diagonal is
exactly the actual driven endpoint ring product with root fixed. -/
theorem scalar_physical_root_marginal {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ) (n : ℕ) (x : ℝ) :
    scalarPhysicalRootDiagonal Ω d f n x =
      ∫ z : Fin n→ℝ, cubicDrivenEndpointWeight Ω
        (fun i : Fin (n+1)=>(d i:ℝ)) (fun i=>f i) (Fin.cons x z) := by
  obtain ⟨a,ha,hcut⟩ := finite_calendar_common_weight (J:=Unit) (Ω:=fun _=>Ω)
    (fun _=>hΩ) d n
  let hw : ∀ y,0≤scalarCalendarWeight (a ()) y := fun _ => (Real.exp_pos _).le
  let hm := rootEnvelope_measurable (a ())
  let hL := rootEnvelope_memLp (ha ())
  let K := rootedCalendarLabel hΩ d f (a ()) n (hcut ())
  calc
    _ = (chain hw hm hL K n).value x x :=
      (rootedCalendarLabel_chain hΩ d f (ha ()) n (hcut ()) n le_rfl x x).symm
    _ = ∫ z : Fin n→ℝ,literalOpenSample K n z x x :=
      physical_chain_eq_literal_interiors hw hm hL K n x x
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ (fun z=>?_)
      change literalOpenSample K n z x x =
        cubicDrivenEndpointWeight Ω (fun i : Fin (n+1)=>(d i:ℝ)) (fun i=>f i) (Fin.cons x z)
      rw [literalOpenSample_closed_root]
      unfold cubicDrivenEndpointWeight
      apply Finset.prod_congr rfl
      intro i _
      unfold K
      rw [rootedCalendarLabel_value hΩ d f _ n (hcut ()) i (Nat.lt_succ_iff.mp i.isLt),
        scalarWord_symm_factor]

theorem scalar_physical_root_measurable {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ) (n : ℕ) :
    Measurable (scalarPhysicalRootDiagonal Ω d f n) := by
  obtain ⟨a,ha,hcut⟩ := finite_calendar_common_weight (J:=Unit) (Ω:=fun _=>Ω)
    (fun _=>hΩ) d n
  let K := rootedCalendarLabel hΩ d f (a ()) n (hcut ())
  have he (x : ℝ) : scalarPhysicalRootDiagonal Ω d f n x =
      (chain (fun _ => (Real.exp_pos _).le) (rootEnvelope_measurable (a ()))
        (rootEnvelope_memLp (ha ())) K n).value x x :=
    (rootedCalendarLabel_chain hΩ d f (ha ()) n (hcut ()) n le_rfl x x).symm
  rw [show (scalarPhysicalRootDiagonal Ω d f n) =
    (fun x=>(chain (fun _ => (Real.exp_pos _).le) (rootEnvelope_measurable (a ()))
      (rootEnvelope_memLp (ha ())) K n).value x x) from funext he]
  exact (chain (fun _ => (Real.exp_pos _).le) (rootEnvelope_measurable (a ()))
    (rootEnvelope_memLp (ha ())) K n).jointly.comp (measurable_id.prodMk measurable_id)

theorem scalar_physical_root_nonnegative {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ) (n : ℕ) (x : ℝ) :
    0≤scalarPhysicalRootDiagonal Ω d f n x := by
  rw [scalar_physical_root_marginal hΩ d f n x]
  apply integral_nonneg
  intro z
  unfold cubicDrivenEndpointWeight
  apply Finset.prod_nonneg
  intro i _
  unfold drivenKernel
  exact mul_nonneg (Real.exp_pos _).le (kernel_pos hΩ (d i).property _ _).le

theorem scalar_physical_root_partition {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ) (n : ℕ) :
    (∫ x,scalarPhysicalRootDiagonal Ω d f n x) =
      ∫ z,cubicDrivenEndpointWeight Ω (fun i : Fin (n+1)=>(d i:ℝ)) (fun i=>f i) z :=
  scalar_oneSlab_closed_ring hΩ d f n

theorem scalar_physical_root_partition_pos {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ) (n : ℕ) :
    0 < ∫ x,scalarPhysicalRootDiagonal Ω d f n x := by
  rw [scalar_physical_root_partition hΩ d f n]
  exact cubic_driven_partition_pos hΩ _ _ (fun i=>(d i).property)

def scalarPhysicalRootDensity (Ω : ℝ) (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  (∫ y,scalarPhysicalRootDiagonal Ω d f n y)⁻¹ * scalarPhysicalRootDiagonal Ω d f n x

theorem scalar_physical_root_density_nonnegative {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ) (n : ℕ) (x : ℝ) :
    0≤scalarPhysicalRootDensity Ω d f n x :=
  mul_nonneg (inv_nonneg.mpr (scalar_physical_root_partition_pos hΩ d f n).le)
    (scalar_physical_root_nonnegative hΩ d f n x)

theorem scalar_physical_root_density_measurable {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ) (n : ℕ) :
    Measurable (scalarPhysicalRootDensity Ω d f n) :=
  measurable_const.mul (scalar_physical_root_measurable hΩ d f n)

theorem scalar_physical_root_density_integrable {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ) (n : ℕ) :
    Integrable (scalarPhysicalRootDensity Ω d f n) := by
  have hi : Integrable (scalarPhysicalRootDiagonal Ω d f n) :=
    Integrable.of_integral_ne_zero (scalar_physical_root_partition_pos hΩ d f n).ne'
  exact hi.const_mul _

theorem scalar_physical_root_density_mass {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ) (n : ℕ) :
    (∫ x,scalarPhysicalRootDensity Ω d f n x)=1 := by
  unfold scalarPhysicalRootDensity
  rw [integral_const_mul,inv_mul_cancel₀ (scalar_physical_root_partition_pos hΩ d f n).ne']

/-- Equality of the actual conditioned rooted measure, not just its
first few moments. Thus every bounded exterior coordinate observable
can be integrated through this exact physical Gaussian. -/
theorem scalar_actual_calendar_root_measure {Ω : ℝ} (hΩ : 0<Ω)
    (d : ℕ→{t : ℝ // 0<t}) (f : ℕ→ℝ) (n : ℕ) :
    Measure.map (fun z : Fin (n+1)→ℝ=>z 0)
      (cubicEndpointLaw Ω (fun i=>(d i:ℝ)) (fun i=>f i)) =
      volume.withDensity (fun x=>ENNReal.ofReal (scalarPhysicalRootDensity Ω d f n x)) := by
  let dt (i : Fin (n+1)) := (d i:ℝ)
  let ft (i : Fin (n+1)) := f i
  let W := cubicDrivenEndpointWeight Ω dt ft
  let G := scalarPhysicalRootDensity Ω d f n
  let L := cubicEndpointLaw Ω dt ft
  let E (z : Fin (n+1)→ℝ) := z 0
  let R := (volume : Measure ℝ).withDensity (fun x=>ENNReal.ofReal (G x))
  have hD : ∀i,0<dt i := fun i=>(d i).property
  have hA : Measurable E := measurable_pi_apply 0
  let hL : IsProbabilityMeasure L := cubic_endpoint_law_probability hΩ dt ft hD
  let hLE : IsProbabilityMeasure (Measure.map E L) :=
    ((Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance)
  have hGm : Measurable G := scalar_physical_root_density_measurable hΩ d f n
  have hGi : Integrable G := scalar_physical_root_density_integrable hΩ d f n
  have hGn : ∀x,0≤G x := scalar_physical_root_density_nonnegative hΩ d f n
  let hR : IsProbabilityMeasure R := ⟨by
    unfold R
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hGn)]
    change ENNReal.ofReal (∫ x,scalarPhysicalRootDensity Ω d f n x)=1
    rw [scalar_physical_root_density_mass hΩ d f n]
    exact ENNReal.ofReal_one⟩
  change Measure.map E L = R
  ext S hS
  let H (x : ℝ) : ℝ := S.indicator (fun _=>1) x
  have hHm : Measurable H := measurable_const.indicator hS
  have hHn (x : ℝ) : ‖H x‖≤1 := by
    by_cases hx : x∈S <;> simp [H,hx]
  have hWi : Integrable W := Integrable.of_integral_ne_zero
    (cubic_driven_partition_pos hΩ dt ft hD).ne'
  have hI : Integrable (fun y=>H (E y)*W y) :=
    hWi.bdd_mul (hHm.comp hA).aestronglyMeasurable (ae_of_all _ (fun y=>hHn (E y)))
  have hswap := physical_integral_fin_cons (fun y=>H (E y)*W y) hI
  have hinner (x : ℝ) : (∫ z : Fin n→ℝ,H (E (Fin.cons x z))*W (Fin.cons x z)) =
      H x*scalarPhysicalRootDiagonal Ω d f n x := by
    simp only [E,Fin.cons_zero,integral_const_mul]
    rw [scalar_physical_root_marginal hΩ d f n x]
  simp_rw [hinner] at hswap
  suffices he : (∫ x,H x ∂Measure.map E L) = ∫ x,H x ∂R by
    unfold H at he
    simp only [integral_indicator hS,integral_const,smul_eq_mul,mul_one,
      measureReal_def,Measure.restrict_apply_univ] at he
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he
  rw [integral_map hA.aemeasurable hHm.aestronglyMeasurable]
  change (∫ y,(fun z=>H (E z)) y ∂cubicEndpointLaw Ω dt ft) = _
  rw [cubic_endpoint_law_integral hΩ dt ft hD,hswap]
  let N (x : ℝ) : ℝ≥0 := Real.toNNReal (G x)
  have hhGm : Measurable N := measurable_real_toNNReal.comp hGm
  change _=∫ x,H x ∂volume.withDensity (fun x=>(N x:ℝ≥0∞))
  rw [integral_withDensity_eq_integral_smul hhGm H]
  have hZ : (∫ y, W y) = ∫ x,scalarPhysicalRootDiagonal Ω d f n x :=
    (scalar_physical_root_partition hΩ d f n).symm
  change (∫ y,W y)⁻¹*(∫ x,H x*scalarPhysicalRootDiagonal Ω d f n x)=_
  rw [hZ,←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x=>?_
  change _=(N x:ℝ)*H x
  unfold N
  rw [Real.coe_toNNReal _ (hGn x)]
  unfold G scalarPhysicalRootDensity
  ring

#print axioms scalar_physical_root_marginal
#print axioms scalar_actual_calendar_root_measure

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKFockRootedModeProduct


noncomputable section
open Set Filter Finset MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

/-- Exact pushforward of the realized finite physical joint circle to
its actual initial spatial point. No auxiliary Gaussian mean or
measurement clock is substituted in this definition. -/
def physicalCalendarRootLaw (Ω : J→ℝ) (d : ℕ→{t : ℝ // 0<t})
    (f : J→ℕ→ℝ) (n : ℕ) : Measure (J→ℝ) :=
  Measure.map (fun z : J→Fin (n+1)→ℝ => fun j => z j 0)
    (Measure.pi (fun j=>cubicEndpointLaw (Ω j) (fun i=>(d i:ℝ)) (fun i=>f j i)))

theorem physical_calendar_root_modes_density {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (d : ℕ→{t : ℝ // 0<t}) (f : J→ℕ→ℝ) (n : ℕ) :
    physicalCalendarRootLaw Ω d f n =
      volume.withDensity (fun x : J→ℝ=>ENNReal.ofReal
        (∏ j,scalarPhysicalRootDensity (Ω j) d (f j) n (x j))) := by
  classical
  let μ (j : J) := cubicEndpointLaw (Ω j) (fun i : Fin (n+1)=>(d i:ℝ)) (fun i=>f j i)
  let F (_ : J) (y : Fin (n+1)→ℝ) := y 0
  let R (j : J) := scalarPhysicalRootDensity (Ω j) d (f j) n
  let hμ (j : J) : IsProbabilityMeasure (μ j) :=
    cubic_endpoint_law_probability (hΩ j) _ _ (fun i=>(d i).property)
  let hmap (j : J) : IsProbabilityMeasure (Measure.map (F j) (μ j)) :=
    ((Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance)
  change Measure.map (fun x j=>F j (x j)) (Measure.pi μ) = _
  rw [Measure.pi_map_pi (fun _=>(measurable_pi_apply 0).aemeasurable)]
  have he (j : J) :
      Measure.map (F j) (μ j) = volume.withDensity (fun x=>ENNReal.ofReal (R j x)) :=
    scalar_actual_calendar_root_measure (hΩ j) d (f j) n
  have hEq : (fun j=>Measure.map (F j) (μ j)) =
      (fun j=>volume.withDensity (fun x=>ENNReal.ofReal (R j x))) := funext he
  rw [hEq]
  apply Measure.pi_eq
  intro s hs
  have hpos (j : J) (x : ℝ) : 0≤R j x :=
    scalar_physical_root_density_nonnegative (hΩ j) d (f j) n x
  have hI (j : J) : Integrable (R j) ((volume : Measure ℝ).restrict (s j)) :=
    (scalar_physical_root_density_integrable (hΩ j) d (f j) n).restrict
  have hProd : Integrable (fun x : J→ℝ=>∏ j,R j (x j))
      (Measure.pi (fun j=>(volume : Measure ℝ).restrict (s j))) :=
    Integrable.fintype_prod hI
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x : J→ℝ,ENNReal.ofReal (∏ j,R j (x j))
    ∂(Measure.pi (fun _ : J=>(volume : Measure ℝ))).restrict (Set.univ.pi s))=_
  rw [Measure.restrict_pi_pi,
    ←ofReal_integral_eq_lintegral_ofReal hProd (ae_of_all _ (fun x=>prod_nonneg (fun j _=>hpos j (x j)))),
    integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg (fun j _=>integral_nonneg (hpos j))]
  apply Finset.prod_congr rfl
  intro j _
  rw [ofReal_integral_eq_lintegral_ofReal (hI j) (ae_of_all _ (hpos j)),
    withDensity_apply _ (hs j)]

/-- The literal physical diagonal with an arbitrary bounded exterior
coordinate test equals its expectation under the normalized true
one-time joint calendar law times the exact unmarked physical mass. -/
theorem physical_calendar_diagonal_mark_normalized {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (s : Bool) (d : ℕ→{t : ℝ // 0<t}) (a : J→ℝ) (ha : ∀j,0<a j)
    (n : ℕ) (hcut : ∀ j i,i≤n→a j≤diagRate (Ω j) (d i)/8)
    (q : (J→ℝ)→ℝ) :
    (∫ x,q x*(physicalCalendarKernel hΩ g s d a ha n hcut).value x x) =
      (Real.exp (physicalModesCalendarAction Ω g (fun i : Fin (n+1)=>(d i:ℝ))
        (fun i=>spinAfter s i))*freeSpatialOscillatorFactor Ω (orderedClockSum (fun i=>d i) n)) *
        (∫ x,q x ∂physicalCalendarRootLaw Ω d
          (fun j i=>physicalSpinForce Ω g (spinAfter s i) j) n) := by
  classical
  let f (j : J) (i : ℕ) := physicalSpinForce Ω g (spinAfter s i) j
  let F (j : J) := scalarPhysicalRootDiagonal (Ω j) d (f j) n
  let Z (j : J) := ∫ x,F j x
  let G (j : J) := scalarPhysicalRootDensity (Ω j) d (f j) n
  have hdiag (x : J→ℝ) :
      (physicalCalendarKernel hΩ g s d a ha n hcut).value x x = ∏ j,F j (x j) :=
    actual_physical_calendar_modes hΩ g s d a ha n hcut x x
  have hpos (j : J) : 0<Z j := scalar_physical_root_partition_pos (hΩ j) d (f j) n
  have hFactor (x : J→ℝ) : (∏ j,F j (x j))=(∏ j,Z j)*(∏ j,G j (x j)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    change F j (x j)=Z j*((Z j)⁻¹*F j (x j))
    rw [←mul_assoc,mul_inv_cancel₀ (hpos j).ne',one_mul]
  have hNorm : (∏ j,Z j) =
      Real.exp (physicalModesCalendarAction Ω g (fun i : Fin (n+1)=>(d i:ℝ))
        (fun i=>spinAfter s i))*freeSpatialOscillatorFactor Ω (orderedClockSum (fun i=>d i) n) := by
    have h := actual_physical_closed_calendar_influence hΩ g s d a ha n hcut
    simp_rw [hdiag] at h
    rw [integral_fintype_prod_volume_eq_prod (𝕜:=ℝ) (ι:=J) (E:=fun _=>ℝ)] at h
    exact h
  have hProdM : Measurable (fun x : J→ℝ => ∏ j,G j (x j)) := by
    apply Finset.measurable_prod
    intro j _
    exact (scalar_physical_root_density_measurable (hΩ j) d (f j) n).comp
      (measurable_pi_apply j)
  have hProdN (x : J→ℝ) : 0≤∏ j,G j (x j) :=
    Finset.prod_nonneg (fun j _=>scalar_physical_root_density_nonnegative (hΩ j) d (f j) n (x j))
  rw [←hNorm,physical_calendar_root_modes_density hΩ d f n]
  let N (x : J→ℝ) : ℝ≥0 := Real.toNNReal (∏ j,G j (x j))
  have hNm : Measurable N := measurable_real_toNNReal.comp hProdM
  change _=(∏ j,Z j)*∫ x,q x ∂volume.withDensity (fun x=>(N x:ℝ≥0∞))
  rw [integral_withDensity_eq_integral_smul hNm q,←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ (fun x=>?_)
  change q x*(physicalCalendarKernel hΩ g s d a ha n hcut).value x x =
    (∏ j,Z j)*((N x:ℝ)*q x)
  rw [hdiag,hFactor]
  unfold N
  rw [Real.coe_toNNReal _ (hProdN x)]
  ring

#print axioms physical_calendar_root_modes_density
#print axioms physical_calendar_diagonal_mark_normalized
end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKFockExteriorClockNormalization


noncomputable section
open Set Filter MeasureTheory Finset Marked
open scoped InnerProductSpace Topology ENNReal NNReal lp BigOperators

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
def exteriorPhysicalCalendarMark (Ω g : J→ℝ) (q : Bool→(J→ℝ)→ℝ)
    (n : ℕ) (d : Fin (n+1)→ℝ) (s : Bool) : ℝ :=
  if hd : ∀ i,0<d i then
      ∫ x,q s x ∂physicalCalendarRootLaw Ω (extendPositiveClock d hd)
        (fun j i=>physicalSpinForce Ω g (spinAfter s i) j) n
    else 0

private theorem exterior_occupation_place (s : Bool) (k : J→ℕ) :
    originalOccupationBasis (s,k) = originalSpinPlace s (lp.single 2 k 1) := by
  rw [originalOccupationBasis_at]
  symm
  apply lp.ext
  funext i
  rcases i with ⟨r,j⟩
  by_cases hr : r=s
  · subst r
    simp [originalSpinPlace_at,Pi.single_apply]
  · simp [originalSpinPlace_at,hr]

theorem originalExteriorGapTrace_physical_root_mark {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) (hYb : ‖Y‖≤1)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (q : Bool→(J→ℝ)→ℝ) (hq : ∀r,Measurable (q r))
    (C : ℝ) (hC : 0≤C) (hQ : ∀ r x,|q r x|≤C)
    (hY : ∀ r z,Y (originalSpinPlace r z)=originalSpinPlace r
      (U.symm (boundedCoordinateMul (q r) (hq r) C hC (hQ r) (U z))))
    (n : ℕ) (d : Fin (n+1)→ℝ) (hd : ∀i,0<d i) :
    let β := ∑ i,d i
    let K := SKCold.Winding.periodizedBath β (originalBareTime Ω g)
    originalExteriorGapTrace hΩ Γ g Y n d =
      if Even n then (Γ^n*originalCommonRingNormalizer Ω β) *
        ∑ s : Bool,Real.exp (commonPhysicalSpinCalendarAction K d (fun i=>spinAfter s i)) *
          exteriorPhysicalCalendarMark Ω g q n d s else 0 := by
  intro β K
  let t := extendPositiveClock d hd
  let a := physicalCalendarRate hΩ t n
  have ha := physicalCalendarRate_pos hΩ t n
  have hac := physicalCalendarRate_bound hΩ t n
  have ht : (fun i : Fin (n+1)=>(t i:ℝ))=d := funext (extendPositiveClock_apply d hd)
  have hsum : orderedClockSum (fun i=>t i) n=β := extendedPhysicalClock_sum d hd
  have hb (s : Bool) : physicalModesCalendarAction Ω g
      (fun i : Fin (n+1)=>(t i:ℝ)) (fun i=>spinAfter s i) =
      commonPhysicalSpinCalendarAction K d (fun i=>spinAfter s i) := by
    have hm := physical_modes_action_is_common_ring hΩ g d hd (fun i=>spinAfter s i)
    rw [ht]
    exact hm
  let G (i : SKFock.Index J) := ⟪originalOccupationBasis i,
    Y (originalGapWord hΩ Γ g (originalOccupationBasis i) n d)⟫_ℝ
  have hg := original_exterior_gap_basis_summable hΩ Γ g Y hYb n d hd
  change (∑' i,G i)=_
  change Summable G at hg
  rw [hg.tsum_prod,tsum_fintype]
  have hf (s : Bool) (k : J→ℕ) :
      G (s,k)=⟪originalSpinPlace s (lp.single 2 k 1),Y
        (originalCalendarWord Ω g hΩ Γ t (originalSpinPlace s (lp.single 2 k 1)) n)⟫_ℝ := by
    unfold G
    rw [exterior_occupation_place,←ht,originalGapWord_eq]
  simp_rw [hf]
  have hreal (s : Bool) :=
    original_calendar_exterior_physical_trace_diag hΩ Γ g s t a ha n hac U hU Y q hq C hC hQ hY
  by_cases h : Even n
  · rw [if_pos h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [hreal s,if_pos h,physical_calendar_diagonal_mark_normalized hΩ g s t a ha n hac (q s),
      hb s,hsum,exteriorPhysicalCalendarMark,dif_pos hd,originalCommonRingNormalizer]
    ring
  · simp_rw [hreal,if_neg h,Finset.sum_const_zero]

omit [DecidableEq J] in
def exteriorPhysicalLoopSample (Ω g : J→ℝ) (q : Bool→(J→ℝ)→ℝ)
    (β : ℝ) (n : ℕ) (a : Fin n→ℝ) : ℝ :=
  if Even n then
    ∑ s : Bool, Real.exp (originalUncenteredSpinAction β
      (SKCold.Winding.periodizedBath β (originalBareTime Ω g))
      (physicalAbsoluteClockPath s a)) *
      exteriorPhysicalCalendarMark Ω g q n (absoluteCalendarGaps n β a) s
  else 0

omit [DecidableEq J] in
def exteriorPhysicalClockUnnormalized (Ω : J→ℝ) (Γ : ℝ) (g : J→ℝ)
    (β : ℝ) (q : Bool→(J→ℝ)→ℝ) : ℝ :=
  ((1/2)*Real.exp (-Γ*β))*∑' n,Γ^n*
    (∫ a in strictAbsoluteCalendar n β,exteriorPhysicalLoopSample Ω g q β n a)

private theorem originalExteriorGapIntegral_clock_mark {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) (hYb : ‖Y‖≤1)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (q : Bool→(J→ℝ)→ℝ) (hq : ∀r,Measurable (q r))
    (C : ℝ) (hC : 0≤C) (hQ : ∀ r x,|q r x|≤C)
    (hY : ∀ r z,Y (originalSpinPlace r z)=originalSpinPlace r
      (U.symm (boundedCoordinateMul (q r) (hq r) C hC (hQ r) (U z))))
    {β : ℝ} (hβ : 0<β) (n : ℕ) :
    gapCalendarIntegral n β (originalExteriorGapTrace hΩ Γ g Y n) =
      (Γ^n*originalCommonRingNormalizer Ω β)*
        (∫ a in strictAbsoluteCalendar n β,exteriorPhysicalLoopSample Ω g q β n a) := by
  rw [original_exterior_gap_integral_absolute_simplex hΩ Γ g Y hYb n hβ,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (strictAbsoluteCalendar_measurable n β)] with a ha
  let d := absoluteCalendarGaps n β a
  have hd := absoluteCalendarGaps_pos n hβ ha
  have hs := absoluteCalendarGaps_total n β a
  let K := SKCold.Winding.periodizedBath β (originalBareTime Ω g)
  obtain ⟨B,_,hBK⟩ := physical_periodized_bare_uniform hΩ g hβ
  have hK : Measurable K := by
    rw [show K=originalFoldedBath Ω g β from periodized_original_bare_time hΩ g hβ]
    exact (original_foldedBath_continuous hΩ g hβ).measurable
  have h := originalExteriorGapTrace_physical_root_mark hΩ Γ g Y hYb U hU q hq C hC hQ hY n d hd
  dsimp only at h
  rw [hs] at h
  rw [h]
  by_cases hOn : Even n
  · rw [if_pos hOn,exteriorPhysicalLoopSample,if_pos hOn]
    apply congrArg (fun R => Γ^n*originalCommonRingNormalizer Ω β*R)
    apply Finset.sum_congr rfl
    intro s _
    have hAct := original_absolute_clock_action_eq_continuous hβ ha s hK hBK
    change Real.exp (commonPhysicalSpinCalendarAction K d (fun i=>spinAfter s i)) *
      exteriorPhysicalCalendarMark Ω g q n d s =
      Real.exp (originalUncenteredSpinAction β K (physicalAbsoluteClockPath s a)) *
      exteriorPhysicalCalendarMark Ω g q n d s
    rw [hAct]
  · rw [if_neg hOn,exteriorPhysicalLoopSample,if_neg hOn,mul_zero]

/-- Exact original bounded exterior marker trace at one physical time,
relative to the original closed fair Poisson clock, with the same
zero-point and oscillator partition factor as the unmarked trace.
Sparse flip counts or an effective Gaussian are not substituted. -/
theorem original_exterior_clock_raw {I : Type*} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g x=ell i • b i)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) (hYb : ‖Y‖≤1)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (q : Bool→(J→ℝ)→ℝ) (hq : ∀r,Measurable (q r))
    (C : ℝ) (hC : 0≤C) (hQ : ∀ r x,|q r x|≤C)
    (hY : ∀ r z,Y (originalSpinPlace r z)=originalSpinPlace r
      (U.symm (boundedCoordinateMul (q r) (hq r) C hC (hQ r) (U z))))
    {β : ℝ} (hβ : 0<β) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    (∑' i,⟪b i,Y (V β (b i))⟫_ℝ) =
      (2*Real.exp (Γ*β)*originalCommonRingNormalizer Ω β)*
        exteriorPhysicalClockUnnormalized Ω Γ g β q := by
  intro V
  rw [original_full_ordered_trace_exterior hΩ Γ g b ell hb Y hYb hβ]
  simp_rw [originalExteriorGapIntegral_clock_mark hΩ Γ g Y hYb U hU q hq C hC hQ hY hβ]
  unfold exteriorPhysicalClockUnnormalized
  let Z := originalCommonRingNormalizer Ω β
  let F (n : ℕ) :=
    ∫ a in strictAbsoluteCalendar n β,exteriorPhysicalLoopSample Ω g q β n a
  have he (n : ℕ) : (Γ^n*Z)*F n=Z*(Γ^n*F n) := by ring
  change (∑' n,(Γ^n*Z)*F n)=
    (2*Real.exp (Γ*β)*Z)*((1/2*Real.exp (-Γ*β))*(∑' n,Γ^n*F n))
  simp_rw [he,tsum_mul_left]
  have hE : Real.exp (Γ*β)*Real.exp (-Γ*β)=1 := by
    rw [←Real.exp_add,show Γ*β+ -Γ*β=0 by ring,Real.exp_zero]
  linear_combination - Z*(∑' n,Γ^n*F n)*hE

/-- Normalized original physical one-time observable, with the actual
same closed-loop denominator as the exact unmarked Gibbs response. -/
theorem original_exterior_clock_normalized {I : Type*} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (hΓ : 0≤Γ) (g : J→ℝ) (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g x=ell i • b i)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) (hYb : ‖Y‖≤1)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (q : Bool→(J→ℝ)→ℝ) (hq : ∀r,Measurable (q r))
    (C : ℝ) (hC : 0≤C) (hQ : ∀ r x,|q r x|≤C)
    (hY : ∀ r z,Y (originalSpinPlace r z)=originalSpinPlace r
      (U.symm (boundedCoordinateMul (q r) (hq r) C hC (hQ r) (U z))))
    {β : ℝ} (hβ : 0<β) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    (∑' i,⟪b i,Y (V β (b i))⟫_ℝ)/(∑' i,Real.exp (-β*ell i)) =
      exteriorPhysicalClockUnnormalized Ω Γ g β q /
        (∫ y,originalPhysicalLoopWeight β
          (SKCold.Winding.periodizedBath β (originalBareTime Ω g)) y
          ∂originalFairClockMeasure Γ β) := by
  intro V
  rw [original_exterior_clock_raw hΩ Γ g b ell hb Y hYb U hU q hq C hC hQ hY hβ,
    original_actual_physical_partition hΩ Γ g b ell hb hβ,
    original_unmarked_partition_eq_continuous_loop_weight hΩ Γ hΓ g hβ]
  exact mul_div_mul_left _ _ (mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (originalCommonRingNormalizer_pos hΩ hβ)).ne'

#print axioms originalExteriorGapTrace_physical_root_mark
#print axioms original_exterior_clock_raw
#print axioms original_exterior_clock_normalized
end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKFockExteriorClockUnrestrictedBound

noncomputable section
open Set Filter MeasureTheory Finset
open scoped InnerProductSpace Topology ENNReal NNReal lp BigOperators

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem coordinateMul_nonnegative_scale {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (q : X→ℝ) (hq : Measurable q) (C : ℝ) (hC : 0≤C) (hQ : ∀x,|q x|≤C)
    (a : ℝ) (ha : 0≤a) (u : Lp ℝ 2 μ) :
    boundedCoordinateMul (fun x=>a*q x) (measurable_const.mul hq) (a*C)
      (mul_nonneg ha hC) (fun x=>by
        rw [abs_mul,abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (hQ x) ha) u =
      a • boundedCoordinateMul q hq C hC hQ u := by
  apply Lp.ext
  have hAQ (x : X) : |a*q x|≤a*C := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hQ x) ha
  have h₁ := bounded_coordinate_mul_ae (fun x=>a*q x) (measurable_const.mul hq)
    (a*C) (mul_nonneg ha hC) hAQ u
  have h₂ := bounded_coordinate_mul_ae q hq C hC hQ u
  have h₃ := Lp.coeFn_smul a (boundedCoordinateMul q hq C hC hQ u)
  filter_upwards [h₁,h₂,h₃] with x hx hxx hsm
  rw [hx,hsm]
  change (a*q x)*u x=a*(boundedCoordinateMul q hq C hC hQ u) x
  rw [hxx]
  ring

omit [Fintype J] [DecidableEq J] in
private theorem exterior_spin_place_smul (s : Bool) (a : ℝ) (u : FiniteBathFock J) :
    originalSpinPlace s (a • u) = a • originalSpinPlace s u := by
  apply lp.ext
  funext j
  by_cases hj : j.1=s <;> simp [originalSpinPlace_at,hj,lp.coeFn_smul,Pi.smul_apply]

omit [DecidableEq J] in
theorem exteriorPhysicalCalendarMark_scale (Ω g : J→ℝ) (q : Bool→(J→ℝ)→ℝ)
    (r : ℝ) (n : ℕ) (d : Fin (n+1)→ℝ) (s : Bool) :
    exteriorPhysicalCalendarMark Ω g (fun z x=>r*q z x) n d s =
      r*exteriorPhysicalCalendarMark Ω g q n d s := by
  unfold exteriorPhysicalCalendarMark
  split_ifs
  · exact integral_const_mul r (q s)
  · rw [mul_zero]

omit [DecidableEq J] in
theorem exteriorPhysicalLoopSample_scale (Ω g : J→ℝ) (q : Bool→(J→ℝ)→ℝ)
    (r β : ℝ) (n : ℕ) (d : Fin n→ℝ) :
    exteriorPhysicalLoopSample Ω g (fun z x=>r*q z x) β n d =
      r*exteriorPhysicalLoopSample Ω g q β n d := by
  unfold exteriorPhysicalLoopSample
  split_ifs
  · simp_rw [exteriorPhysicalCalendarMark_scale,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  · rw [mul_zero]

omit [DecidableEq J] in
theorem exteriorPhysicalClockUnnormalized_scale (Ω : J→ℝ) (Γ : ℝ) (g : J→ℝ)
    (β : ℝ) (q : Bool→(J→ℝ)→ℝ) (r : ℝ) :
    exteriorPhysicalClockUnnormalized Ω Γ g β (fun z x=>r*q z x) =
      r*exteriorPhysicalClockUnnormalized Ω Γ g β q := by
  unfold exteriorPhysicalClockUnnormalized
  simp_rw [exteriorPhysicalLoopSample_scale,integral_const_mul]
  let H (n : ℕ) := ∫ d in strictAbsoluteCalendar n β,exteriorPhysicalLoopSample Ω g q β n d
  change (1/2*Real.exp (-Γ*β))*(∑' n,Γ^n*(r*H n))=
    r*((1/2*Real.exp (-Γ*β))*(∑' n,Γ^n*H n))
  have hr (n : ℕ) : Γ^n*(r*H n)=r*(Γ^n*H n) := by ring
  simp_rw [hr,tsum_mul_left]
  ring

/-- Arbitrary bounded exterior coordinate multiplier, with no unit norm
condition on the genuine inserted operator. The normalization is
independent of the choice of admissible finite upper bound C. -/
theorem original_exterior_clock_normalized_bounded {I : Type*} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (hΓ : 0≤Γ) (g : J→ℝ) (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g x=ell i • b i)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (q : Bool→(J→ℝ)→ℝ) (hq : ∀r,Measurable (q r))
    (C : ℝ) (hC : 0≤C) (hQ : ∀ r x,|q r x|≤C)
    (hY : ∀ r z,Y (originalSpinPlace r z)=originalSpinPlace r
      (U.symm (boundedCoordinateMul (q r) (hq r) C hC (hQ r) (U z))))
    {β : ℝ} (hβ : 0<β) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    (∑' i,⟪b i,Y (V β (b i))⟫_ℝ)/(∑' i,Real.exp (-β*ell i)) =
      exteriorPhysicalClockUnnormalized Ω Γ g β q /
        (∫ y,originalPhysicalLoopWeight β
          (SKCold.Winding.periodizedBath β (originalBareTime Ω g)) y
          ∂originalFairClockMeasure Γ β) := by
  intro V
  let c : ℝ := max 1 ‖Y‖
  have hc : 0<c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a : ℝ := c⁻¹
  have ha : 0<a := inv_pos.mpr hc
  let Y' := a • Y
  let q' (s : Bool) (x : J→ℝ) := a*q s x
  have hq' (s : Bool) : Measurable (q' s) := measurable_const.mul (hq s)
  have hQ' (s : Bool) (x : J→ℝ) : |q' s x|≤a*C := by
    unfold q'
    rw [abs_mul,abs_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (hQ s x) ha.le
  have hYb' : ‖Y'‖≤1 := by
    unfold Y'
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    change c⁻¹*‖Y‖≤1
    rw [←div_eq_inv_mul,div_le_one₀ hc]
    exact le_max_right _ _
  have hY' (s : Bool) (u : FiniteBathFock J) :
      Y' (originalSpinPlace s u)=originalSpinPlace s
        (U.symm (boundedCoordinateMul (q' s) (hq' s) (a*C) (mul_nonneg ha.le hC)
          (hQ' s) (U u))) := by
    have he := coordinateMul_nonnegative_scale (q s) (hq s) C hC (hQ s) a ha.le (U u)
    change boundedCoordinateMul (q' s) (hq' s) (a*C) (mul_nonneg ha.le hC)
      (hQ' s) (U u) = a • boundedCoordinateMul (q s) (hq s) C hC (hQ s) (U u) at he
    rw [he,U.symm.map_smul,exterior_spin_place_smul]
    change a • Y (originalSpinPlace s u)=_
    rw [hY]
  have he := original_exterior_clock_normalized hΩ Γ hΓ g b ell hb Y' hYb' U hU q' hq'
    (a*C) (mul_nonneg ha.le hC) hQ' hY' hβ
  dsimp only at he
  have hCal : exteriorPhysicalClockUnnormalized Ω Γ g β q' =
      a*exteriorPhysicalClockUnnormalized Ω Γ g β q :=
    exteriorPhysicalClockUnnormalized_scale Ω Γ g β q a
  rw [hCal] at he
  simp only [Y',smul_apply,real_inner_smul_right,tsum_mul_left,mul_div_assoc] at he
  exact (mul_left_cancel₀ ha.ne') he

#print axioms original_exterior_clock_normalized_bounded

end SK.PhysicalRenewal.Mehl
