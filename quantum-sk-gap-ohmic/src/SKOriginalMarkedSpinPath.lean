module

public import SKTraceSplitHS
public import SKOriginalCalendarAction
public import SKOriginalCalendarClosedTrace
public import SKExactOrderedTraceInfrastructure
public import SKOrderedTraceExchange
public import SKOriginalFullThermalPartition
public import SKOriginalContinuousGaussianForce
public import SKOriginalThermalTrace
public import SKActualCalendarForceTilt

@[expose] public section


-- SOURCE SEGMENT SKHilbertTraceDiagonalBasis


noncomputable section
open Set Filter Finset MeasureTheory
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl

variable {I K E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem trace_coeff_square_mass (a : HilbertBasis I ℝ E) (u : E) :
    (∑' i, ENNReal.ofReal (⟪u,a i⟫_ℝ^2)) = ENNReal.ofReal (‖u‖^2) := by
  have he (i : I) : ⟪u,a i⟫_ℝ^2 = ⟪u,a i⟫_ℝ * ⟪a i,u⟫_ℝ := by
    rw [pow_two,real_inner_comm (a i) u]
  have hn (i : I) : 0 ≤ ⟪u,a i⟫_ℝ * ⟪a i,u⟫_ℝ := he i ▸ sq_nonneg _
  simp_rw [he]
  rw [←ENNReal.ofReal_tsum_of_nonneg hn (a.summable_inner_mul_inner u u),
    a.tsum_inner_mul_inner,real_inner_self_eq_norm_sq]

/-- Literal mixed Parseval, not a positivity assumption on mixed
observables. Hilbert–Schmidt mass is the same in any two real frames. -/
theorem actual_hsMass_basis_irrel (a : HilbertBasis I ℝ E) (b : HilbertBasis K ℝ E)
    (S : E→L[ℝ] E) :
    hsMass a S=hsMass b S := by
  calc
    _ = ∑' i,∑' j,ENNReal.ofReal (⟪S (a i),b j⟫_ℝ^2) := by
      unfold hsMass
      exact tsum_congr fun i => (trace_coeff_square_mass b (S (a i))).symm
    _ = ∑' j,∑' i,ENNReal.ofReal (⟪(ContinuousLinearMap.adjoint S) (b j),a i⟫_ℝ^2) := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun j => tsum_congr fun i => by
        rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm (b j) (S (a i))]
    _ = hsMass b (ContinuousLinearMap.adjoint S) := by
      unfold hsMass
      exact tsum_congr fun j => trace_coeff_square_mass a _
    _ = _ := hsMass_adjoint b S

/-- A checked absolutely convergent Hilbert trace can be cyclically exchanged
across two unrelated complete real bases if both factors are HS. -/
theorem actual_cross_frame_trace_cyclic (a : HilbertBasis I ℝ E) (b : HilbertBasis K ℝ E)
    (A B : E→L[ℝ] E) (hA : hsMass a A≠⊤) (hB : hsMass a B≠⊤) :
    (∑' i,⟪a i,A (B (a i))⟫_ℝ)=(∑' j,⟪b j,B (A (b j))⟫_ℝ) := by
  let c (i : I) (j : K) := ⟪(ContinuousLinearMap.adjoint A) (a i),b j⟫_ℝ
  let d (i : I) (j : K) := ⟪b j,B (a i)⟫_ℝ
  have hp (i : I) (j : K) : |c i j*d i j|≤(c i j)^2+(d i j)^2 := by
    rw [abs_mul]
    nlinarith only [sq_abs (c i j),sq_abs (d i j),sq_nonneg (|c i j|-|d i j|),
      mul_nonneg (abs_nonneg (c i j)) (abs_nonneg (d i j))]
  have hc (i : I) : (∑' j,ENNReal.ofReal ((c i j)^2)) =
      ENNReal.ofReal (‖(ContinuousLinearMap.adjoint A) (a i)‖^2) :=
    trace_coeff_square_mass b _
  have hd (i : I) : (∑' j,ENNReal.ofReal ((d i j)^2)) =
      ENNReal.ofReal (‖B (a i)‖^2) := by
    calc
      _ = ∑' j,ENNReal.ofReal (⟪B (a i),b j⟫_ℝ^2) := by
        apply tsum_congr
        intro j
        unfold d
        rw [real_inner_comm (b j) (B (a i))]
      _ = _ := trace_coeff_square_mass b _
  have hs :
      (∑' p : I×K,ENNReal.ofReal |c p.1 p.2*d p.1 p.2|) ≤ hsMass a A+hsMass a B := by
    rw [ENNReal.tsum_prod']
    calc
      _ ≤ ∑' i,∑' j,(ENNReal.ofReal ((c i j)^2)+ENNReal.ofReal ((d i j)^2)) :=
        ENNReal.tsum_le_tsum (fun i => ENNReal.tsum_le_tsum (fun j =>
          (ENNReal.ofReal_le_ofReal (hp i j)).trans_eq (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _))))
      _ = _ := by
        simp_rw [ENNReal.tsum_add,hc,hd]
        change hsMass a (ContinuousLinearMap.adjoint A)+hsMass a B=_
        rw [hsMass_adjoint]
  have hn : (∑' p : I×K,ENNReal.ofReal |c p.1 p.2*d p.1 p.2|)≠⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA,hB⟩) hs
  have hnorm : Summable (fun p : I×K=>|c p.1 p.2*d p.1 p.2|) := by
    have hh := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hn)
    simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_ofReal (abs_nonneg _)] using hh
  have hh : Summable (fun p : I×K=>c p.1 p.2*d p.1 p.2) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hnorm)
  have hswap : Summable (fun p : K×I=>c p.2 p.1*d p.2 p.1) :=
    (Equiv.prodComm K I).summable_iff.mpr hh
  have hleft (i : I) : ⟪a i,A (B (a i))⟫_ℝ=∑' j,c i j*d i j := by
    rw [←A.adjoint_inner_left]
    exact (b.tsum_inner_mul_inner _ _).symm
  have hright (j : K) : ⟪b j,B (A (b j))⟫_ℝ=∑' i,c i j*d i j := by
    unfold c d
    simp_rw [A.adjoint_inner_left,←B.adjoint_inner_left,mul_comm ⟪a _ ,A (b j)⟫_ℝ]
    exact (a.tsum_inner_mul_inner _ _).symm
  simp_rw [hleft,hright]
  rw [←hh.tsum_prod,←hswap.tsum_prod]
  exact ((Equiv.prodComm K I).tsum_eq (fun p : I×K=>c p.1 p.2*d p.1 p.2)).symm

/-- The signed product trace is unchanged by going from the actual
Hamiltonian eigenbasis to the literal spin/occupation basis. -/
theorem actual_hs_product_trace_basis_irrel (a : HilbertBasis I ℝ E) (b : HilbertBasis K ℝ E)
    (A B : E→L[ℝ] E) (hA : hsMass a A≠⊤) (hB : hsMass a B≠⊤) :
    (∑' i,⟪a i,A (B (a i))⟫_ℝ)=(∑' j,⟪b j,A (B (b j))⟫_ℝ) := by
  refine (actual_cross_frame_trace_cyclic a b A B hA hB).trans ?_
  exact actual_cross_frame_trace_cyclic b b B A
    (actual_hsMass_basis_irrel a b B ▸ hB) (actual_hsMass_basis_irrel a b A ▸ hA)

#print axioms actual_hsMass_basis_irrel
#print axioms actual_hs_product_trace_basis_irrel
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalTwoSpinPinsFixed


noncomputable section
open Set Filter MeasureTheory Finset
open scoped InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

omit [Fintype J] in
private theorem original_spinZ_place (s : Bool) (u : FiniteBathFock J) :
    SKFock.spinZ (originalSpinPlace s u) = physicalSpinSign s • originalSpinPlace s u := by
  apply lp.ext
  funext p
  rcases p with ⟨r,q⟩
  rw [SKFock.spinZ_at]
  change SKFock.spinSign (r,q)*originalSpinPlace s u (r,q) =
    physicalSpinSign s*originalSpinPlace s u (r,q)
  rw [originalSpinPlace_at]
  by_cases hr : r=s
  · subst r
    rfl
  · simp [hr]

private theorem original_calendar_smul {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (d : ℕ→{t : ℝ // 0<t}) (a : ℝ) (u : SKFock.Fock J) (n : ℕ) :
    originalCalendarWord Ω g hΩ Γ d (a • u) n = a • originalCalendarWord Ω g hΩ Γ d u n := by
  induction n with
  | zero => rw [originalCalendarWord,originalCalendarWord,map_smul]
  | succ n hn =>
    simp only [originalCalendarWord,hn,map_smul,smul_smul]
    rw [mul_comm Γ a]

private theorem spinAfter_add_private (s : Bool) (n m : ℕ) :
    spinAfter (spinAfter s n) m=spinAfter s (n+m) := by
  induction m with
  | zero => rfl
  | succ m hm =>
    change Bool.not (spinAfter (spinAfter s n) m) = Bool.not (spinAfter s (n+m))
    rw [hm]

/-- The actual finite transverse calendar word with the two genuine original
spin observables inserted at the two declared cut times. The marks do
not alter the spin or contribute a flip; both literal spin signs are kept. -/
def originalTwoSpinPinWord {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (d e : ℕ→{t : ℝ // 0<t}) (n m : ℕ) (u : SKFock.Fock J) : SKFock.Fock J :=
  originalCalendarWord Ω g hΩ Γ e
    (SKFock.spinZ (originalCalendarWord Ω g hΩ Γ d (SKFock.spinZ u) n)) m

/-- Genuine two-spin marked action at two concrete nontruncated physical
calendars. The product of the two observed spin signs arises from the
actual diagonal physical spin operator, not from a trial path insertion. -/
theorem original_two_spin_pin_action {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (d e : ℕ→{t : ℝ // 0<t}) (n m : ℕ) (s : Bool)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (u : FiniteBathFock J) :
    let a := Γ^n*Real.exp ((∑ k∈range (n+1), (d k : ℝ))*zeroPoint Ω)
    let b := Γ^m*Real.exp ((∑ k∈range (m+1), (e k : ℝ))*zeroPoint Ω)
    let q := spinAfter s n
    originalTwoSpinPinWord hΩ Γ g d e n m (originalSpinPlace s u) =
      (physicalSpinSign s*physicalSpinSign q*a*b) •
        originalSpinPlace (spinAfter s (n+m))
          (U.symm (physicalCalendarWord Ω g hΩ q e
            (physicalCalendarWord Ω g hΩ s d (U u) n) m)) := by
  intro a b q
  unfold originalTwoSpinPinWord
  rw [original_spinZ_place,original_calendar_smul,
    original_calendar_action hΩ Γ g s d U hU, map_smul,map_smul,original_spinZ_place]
  simp only [original_calendar_smul]
  rw [original_calendar_action hΩ Γ g (spinAfter s n) e U hU,U.apply_symm_apply,spinAfter_add_private]
  simp only [smul_smul]
  unfold a b q
  congr 1
  ring

/-- Actual fixed two-pin signed occupation trace as the product of the two
closed physical Gaussian slab kernels. The external cut marks are kept
at their original clocks, not converted into additional jumps. -/
theorem original_two_spin_pin_closed_trace {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (d e : ℕ→{t : ℝ // 0<t}) (n m : ℕ) (s : Bool)
    (a : J→ℝ) (ha : ∀j,0<a j)
    (hd : ∀ j k,k≤n→a j≤diagRate (Ω j) (d k)/8)
    (he : ∀ j k,k≤m→a j≤diagRate (Ω j) (e k)/8)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z) :
    let A := Γ^n*Real.exp ((∑ k∈range (n+1), (d k : ℝ))*zeroPoint Ω)
    let B := Γ^m*Real.exp ((∑ k∈range (m+1), (e k : ℝ))*zeroPoint Ω)
    let q := spinAfter s n
    (∑' p : J→ℕ, ⟪originalSpinPlace s (lp.single 2 p 1),
      originalTwoSpinPinWord hΩ Γ g d e n m (originalSpinPlace s (lp.single 2 p 1))⟫_ℝ) =
      if s=spinAfter s (n+m) then
        (physicalSpinSign s*physicalSpinSign q*A*B) *
          ∫ x,∫ y,(physicalCalendarKernel hΩ g q e a ha m he).value y x *
            (physicalCalendarKernel hΩ g s d a ha n hd).value x y
      else 0 := by
  intro A B q
  let P := (physicalCalendarKernel hΩ g s d a ha n hd)
  let Q := (physicalCalendarKernel hΩ g q e a ha m he)
  let C := physicalSpinSign s*physicalSpinSign q*A*B
  let b : HilbertBasis (J→ℕ) ℝ (FiniteBathSpatial J) := HilbertBasis.ofRepr U.symm
  have hb (p : J→ℕ) : b p=U (lp.single 2 p 1) := by
    refine (b.repr_symm_single p).symm.trans ?_
    change U.symm.symm (lp.single 2 p 1)=_
    rw [LinearIsometryEquiv.symm_symm]
  let hWa := gaussianCalendarWeight_meas a
  let hWb := gaussianCalendarWeight_memLp a ha
  have hP (u : FiniteBathSpatial J) :
      (P.toPhysical hWa hWb).operator u = physicalCalendarWord Ω g hΩ s d u n :=
    physical_calendar_kernel_action hΩ g s d a ha n hd u
  have hQ (u : FiniteBathSpatial J) :
      (Q.toPhysical hWa hWb).operator u = physicalCalendarWord Ω g hΩ q e u m :=
    physical_calendar_kernel_action hΩ g q e a ha m he u
  have hPair := BoundedPhysicalKernel.closed_physical_pair_trace hWa hWb b Q P
  simp_rw [hb,hP,hQ] at hPair
  by_cases hpar : s=spinAfter s (n+m)
  · rw [if_pos hpar]
    have hmark (p : J→ℕ) :
        ⟪originalSpinPlace s (lp.single 2 p 1),
          originalTwoSpinPinWord hΩ Γ g d e n m (originalSpinPlace s (lp.single 2 p 1))⟫_ℝ =
          C*⟪U (lp.single 2 p 1),physicalCalendarWord Ω g hΩ q e
             (physicalCalendarWord Ω g hΩ s d (U (lp.single 2 p 1)) n) m⟫_ℝ := by
      rw [original_two_spin_pin_action hΩ Γ g d e n m s U hU,real_inner_smul_right,originalSpinPlace_inner]
      rw [if_pos hpar,←U.inner_map_map,U.apply_symm_apply]
    simp_rw [hmark]
    rw [tsum_mul_left,hPair]
  · rw [if_neg hpar]
    have hmark (p : J→ℕ) :
        ⟪originalSpinPlace s (lp.single 2 p 1),
          originalTwoSpinPinWord hΩ Γ g d e n m (originalSpinPlace s (lp.single 2 p 1))⟫_ℝ=0 := by
      rw [original_two_spin_pin_action hΩ Γ g d e n m s U hU,real_inner_smul_right,originalSpinPlace_inner]
      rw [if_neg hpar,mul_zero]
    simp only [hmark,tsum_zero]

#print axioms original_two_spin_pin_action
#print axioms original_two_spin_pin_closed_trace
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOrderedTwoSlabCalculus


noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology ENNReal

namespace SK.PhysicalRenewal.Mehl

/-- Two literal calendar integrals separated by the declared readout cut.
No reset or product-law assertion is made by the definition. -/
def twoSlabCalendarIntegral (n m : ℕ) (t s : ℝ)
    (f : (Fin (n+1)→ℝ)→(Fin (m+1)→ℝ)→ℝ) : ℝ :=
  gapCalendarIntegral n t (fun d => gapCalendarIntegral m s (f d))

private theorem continuous_inner_calendar (m : ℕ) (s : ℝ)
    {F : (Fin (n+1)→ℝ)→(Fin (m+1)→ℝ)→ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun d => gapCalendarIntegral m s (F d)) :=
  continuous_gapCalendarIntegral m hF continuous_const

/-- Products of the two exact ordered volumes control the absolute marked
Hilbert diagonal. The same bound on each positive two-slab calendar is
used, not a bound on a zero-gap face or a shortened observation clock. -/
theorem twoSlabCalendarIntegral_absolute_sum {I : Type*} (n m : ℕ) {t s M : ℝ}
    (ht : 0<t) (hs : 0<s) (hM : 0≤M) (f : I→(Fin (n+1)→ℝ)→(Fin (m+1)→ℝ)→ℝ)
    (hf : ∀ i,Continuous (Function.uncurry (f i)))
    (hb : ∀ d e,(∀ j,0<d j) → (∑ j,d j)=t → (∀ j,0<e j) → (∑ j,e j)=s →
      (∑' i,ENNReal.ofReal |f i d e|)≤ENNReal.ofReal M) :
    (∑' i,ENNReal.ofReal |twoSlabCalendarIntegral n m t s (f i)|) ≤
      ENNReal.ofReal (M*orderedVolume m s*orderedVolume n t) := by
  have hvol : 0≤orderedVolume m s := by rw [orderedVolume_factorial]; positivity
  apply gapCalendarIntegral_absolute_sum n ht (mul_nonneg hM hvol)
    (fun i d => gapCalendarIntegral m s (f i d))
    (fun i => continuous_inner_calendar m s (hf i))
  intro d hd hdt
  exact gapCalendarIntegral_absolute_sum m hs hM (fun i => f i d)
    (fun i => (hf i).comp (continuous_const.prodMk continuous_id))
    (fun e he hse => hb d e hd hdt he hse)

/-- Signed dominated convergence through the exact two-slab observation
calendar, with no hypothesis on limits on null degenerate gap faces. -/
theorem twoSlabCalendarIntegral_tendsto {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    (n m : ℕ) {t s M : ℝ} (ht : 0<t) (hs : 0<s) (hM : 0≤M)
    (F : I→(Fin (n+1)→ℝ)→(Fin (m+1)→ℝ)→ℝ)
    (f : (Fin (n+1)→ℝ)→(Fin (m+1)→ℝ)→ℝ)
    (hF : ∀ i,Continuous (Function.uncurry (F i)))
    (hb : ∀ i d e,(∀ j,0<d j) → (∑ j,d j)=t → (∀ j,0<e j) → (∑ j,e j)=s →
      ‖F i d e‖≤M)
    (hl : ∀ d e,(∀ j,0<d j) → (∑ j,d j)=t → (∀ j,0<e j) → (∑ j,e j)=s →
      Tendsto (fun i => F i d e) l (𝓝 (f d e))) :
    Tendsto (fun i => twoSlabCalendarIntegral n m t s (F i)) l
      (𝓝 (twoSlabCalendarIntegral n m t s f)) := by
  have hvol : 0≤orderedVolume m s := by rw [orderedVolume_factorial]; positivity
  have hc (i : I) (d : Fin (n+1)→ℝ) : Continuous (F i d) :=
    (hF i).comp (continuous_const.prodMk continuous_id)
  apply gapCalendarIntegral_tendsto n ht (mul_nonneg hM hvol)
    (fun i d => gapCalendarIntegral m s (F i d)) (fun d => gapCalendarIntegral m s (f d))
    (fun i => continuous_inner_calendar m s (hF i))
  · intro i d hd htd
    exact gapCalendarIntegral_bound m hs.le hM (hc i d)
      (continuous_clock_bound_on_closed_gaps m hs (hc i d)
        (fun e he hse => hb i d e hd htd he hse))
  · intro d hd htd
    exact gapCalendarIntegral_tendsto m hs hM (fun i => F i d) (f d) (fun i => hc i d)
      (fun i e he hse => hb i d e hd htd he hse) (fun e he hse => hl d e hd htd he hse)

/-- Finite sums may be evaluated before or after the two actual time
integrations. Combined with the preceding theorem this permits signed
occupation partial sums through both physical clocks. -/
theorem twoSlabCalendarIntegral_finset_sum {I : Type*} (u : Finset I)
    (n m : ℕ) (t s : ℝ) (f : I→(Fin (n+1)→ℝ)→(Fin (m+1)→ℝ)→ℝ)
    (hf : ∀ i∈u,Continuous (Function.uncurry (f i))) :
    twoSlabCalendarIntegral n m t s (fun d e => ∑ i∈u,f i d e)=
      ∑ i∈u,twoSlabCalendarIntegral n m t s (f i) := by
  unfold twoSlabCalendarIntegral
  have h (d : Fin (n+1)→ℝ) :
      gapCalendarIntegral m s (fun e => ∑ i∈u,f i d e)=
        ∑ i∈u,gapCalendarIntegral m s (f i d) :=
    gapCalendarIntegral_finset_sum u m s (fun i => f i d)
      (fun i hi => (hf i hi).comp (continuous_const.prodMk continuous_id))
  simp_rw [h]
  exact gapCalendarIntegral_finset_sum u n t (fun i d => gapCalendarIntegral m s (f i d))
    (fun i hi => continuous_inner_calendar m s (hf i hi))

#print axioms twoSlabCalendarIntegral_absolute_sum
#print axioms twoSlabCalendarIntegral_tendsto
#print axioms twoSlabCalendarIntegral_finset_sum
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKMarkedTraceExchange


noncomputable section
open Set Filter Finset MeasureTheory
open scoped ENNReal

namespace SK.PhysicalRenewal.Mehl

/-- Two physical flip counts and the genuine occupation diagonal form one
absolutely summable series under the exact two-slab factorial factors.
No pairwise cancellation is needed for either trace exchange. -/
theorem marked_trace_exchange {I : Type*} (v : (ℕ×ℕ)→I→ℝ) (dim : ℕ)
    {C a b : ℝ} (hC : 0≤C) (ha : 0≤a) (hb : 0≤b)
    (h : ∀ p : ℕ×ℕ, (∑' i,ENNReal.ofReal |v p i|)≤
      ENNReal.ofReal (C*((p.1:ℝ)+(p.2:ℝ)+2)^dim*
        ((a^p.1/(p.1.factorial:ℝ))*(b^p.2/(p.2.factorial:ℝ))))) :
    Summable (fun p : (ℕ×ℕ)×I => |v p.1 p.2|) ∧
      (∑' i,∑' p,v p i)=(∑' p,∑' i,v p i) := by
  let f (n : ℕ) := ((n:ℝ)+1)^dim*(a^n/(n.factorial:ℝ))
  let g (n : ℕ) := ((n:ℝ)+1)^dim*(b^n/(n.factorial:ℝ))
  have hf (n : ℕ) : 0≤f n := by unfold f; positivity
  have hg (n : ℕ) : 0≤g n := by unfold g; positivity
  have hfS : Summable f := by
    have hh := ordered_word_series_absolute dim (by norm_num : (0:ℝ)≤1) ha (a:=f)
      (fun n => by simp [abs_of_nonneg (hf n),f])
    simpa only [abs_of_nonneg (hf _)] using hh
  have hgS : Summable g := by
    have hh := ordered_word_series_absolute dim (by norm_num : (0:ℝ)≤1) hb (a:=g)
      (fun n => by simp [abs_of_nonneg (hg n),g])
    simpa only [abs_of_nonneg (hg _)] using hh
  let R (p : ℕ×ℕ) := f p.1*g p.2
  have hRS : Summable R := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hf p.1) (hg p.2))).mpr
    refine ⟨fun n => hgS.mul_left (f n),?_⟩
    simp_rw [tsum_mul_left]
    exact hfS.mul_right _
  let M (p : ℕ×ℕ) := (C*(2:ℝ)^dim)*R p
  have hM (p : ℕ×ℕ) : 0≤M p := mul_nonneg (by positivity) (mul_nonneg (hf _) (hg _))
  have hMS : Summable M := hRS.mul_left _
  have hlim (p : ℕ×ℕ) : (∑' i,ENNReal.ofReal |v p i|)≤ENNReal.ofReal (M p) := by
    refine (h p).trans (ENNReal.ofReal_le_ofReal ?_)
    have hp₀ : 0≤(p.1:ℝ)+(p.2:ℝ)+2 := by positivity
    have hp :
        (p.1:ℝ)+(p.2:ℝ)+2≤2*((p.1:ℝ)+1)*((p.2:ℝ)+1) := by
      have h12 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.1) (Nat.cast_nonneg (α:=ℝ) p.2)
      nlinarith only [h12,Nat.cast_nonneg (α:=ℝ) p.1,Nat.cast_nonneg (α:=ℝ) p.2]
    have hh := pow_le_pow_left₀ hp₀ hp dim
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) (by positivity)).trans_eq ?_
    unfold M R f g
    rw [mul_pow,mul_pow]
    ring
  have hFinite : (∑' p : (ℕ×ℕ)×I,ENNReal.ofReal |v p.1 p.2|)≠⊤ := by
    rw [ENNReal.tsum_prod']
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hlim)
    rw [←ENNReal.ofReal_tsum_of_nonneg hM hMS]
    exact ENNReal.ofReal_ne_top
  have hAbs : Summable (fun p : (ℕ×ℕ)×I => |v p.1 p.2|) := by
    have hR := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hFinite)
    simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_ofReal (abs_nonneg _)] using hR
  have hRaw : Summable (fun p : (ℕ×ℕ)×I => v p.1 p.2) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hAbs)
  have hSwap : Summable (fun p : I×(ℕ×ℕ) => v p.2 p.1) :=
    (Equiv.prodComm I (ℕ×ℕ)).summable_iff.mpr hRaw
  refine ⟨hAbs,?_⟩
  rw [←hSwap.tsum_prod,←hRaw.tsum_prod]
  exact (Equiv.prodComm I (ℕ×ℕ)).tsum_eq (fun p : (ℕ×ℕ)×I => v p.1 p.2)

#print axioms marked_trace_exchange
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalTwoSpinPinsSpectralExpansion


noncomputable section
open Set Filter MeasureTheory Finset
open scoped InnerProductSpace Topology ENNReal lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Exact all-vector strong state-series in the untruncated original
operator. Intermediate bounded observation outputs need not belong to
the oscillator energy domain. -/
theorem original_fock_spin_series_all_vectors {I : Type*} {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ u : SKFock.bathDomain Ω, (u:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g u=ell i • b i)
    {β : ℝ} (hβ : 0≤β) (x : SKFock.Fock J) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    let D := originalDiagonalOrbit hΩ g
    V β x = ∑' n,dysonWord D (Γ • originalPauliX) x n β := by
  let c₀ := physicalElastic Ω g
  let c := originalEnergyFloor Ω Γ g
  let C := max c₀ c
  let D := originalDiagonalOrbit hΩ g
  let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
  have h0 := diagonalElastic_nonneg hΩ g
  have h1 := originalEnergyFloor_nonneg hΩ Γ g
  have hD (s : ℝ) (hs : s∈Icc 0 β) : ‖D s‖≤Real.exp (C*s) := by
    refine (originalDiagonalOrbit_norm hΩ g s).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_left hs.1,mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_max_left c₀ c) hs.1
  have hV (s : ℝ) (hs : s∈Icc 0 β) : ‖V s‖≤Real.exp (C*s) := by
    refine (realSpectralHeat_norm_le b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
      (le_max_right s 0)).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_left hs.1,mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_max_right c₀ c) hs.1
  have h := volterra_series (D:=D) (B:=Γ • originalPauliX) (f:=fun t => D t x)
    (v:=fun t => V t x) (R:=‖x‖) hβ
    (originalDiagonalOrbit_continuous hΩ g) (originalDiagonalOrbit_loc hΩ g)
    (originalDiagonalOrbit_continuous hΩ g x) (spectralOrbit_continuous _ _ h1 _ _) hD
    (fun t ht => (D t).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hD t ht) (norm_nonneg _)))
    (fun t ht => (V t).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hV t ht) (norm_nonneg _)))
    (fun t ht => original_fock_transverse_duhamel_all_vectors hΩ Γ g b ell hb ht.1 x)
  simp_rw [volterraIterate_bare] at h
  exact h

/-- The actual true spin insertions have an exact two-slab strong ordered
expansion including all countably many genuine transverse flips on both
sides of the interior mark. This is before any Hilbert trace interchange. -/
theorem original_two_spin_actual_strong_expansion {I : Type*} {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ u : SKFock.bathDomain Ω, (u:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g u=ell i • b i)
    {t s : ℝ} (ht : 0≤t) (hs : 0≤s) (x : SKFock.Fock J) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    let D := originalDiagonalOrbit hΩ g
    let X : SKFock.Fock J→L[ℝ] SKFock.Fock J := Γ • originalPauliX
    V s (SKFock.spinZ (V t (SKFock.spinZ x))) =
      ∑' n, ∑' m, dysonWord D X (SKFock.spinZ (dysonWord D X (SKFock.spinZ x) n t)) m s := by
  intro V D X
  let L := (V s).comp (SKFock.spinZ : SKFock.Fock J→L[ℝ] SKFock.Fock J)
  have hbdy (n : ℕ) : dysonWord D X (SKFock.spinZ x) n t =
      gapCalendarIntegral n t (originalGapWord hΩ Γ g (SKFock.spinZ x) n) :=
    (gapCalendarIntegral_eq_dyson (originalDiagonalOrbit_continuous hΩ g)
      (originalDiagonalOrbit_loc hΩ g) (SKFock.spinZ x) n t).symm
  have hsum : Summable (fun n => dysonWord D X (SKFock.spinZ x) n t) := by
    simp_rw [hbdy]
    exact originalGapWord_integral_summable hΩ Γ g (SKFock.spinZ x) ht
  have hshort := original_fock_spin_series_all_vectors hΩ Γ g b ell hb ht (SKFock.spinZ x)
  change L (V t (SKFock.spinZ x))=_
  change V t (SKFock.spinZ x) = ∑' n,dysonWord D X (SKFock.spinZ x) n t at hshort
  rw [hshort,L.map_tsum hsum]
  apply tsum_congr
  intro n
  exact original_fock_spin_series_all_vectors hΩ Γ g b ell hb hs
    (SKFock.spinZ (dysonWord D X (SKFock.spinZ x) n t))

/-- Source-grade signed cyclic spin trace agrees between the original
spectral frame and canonical spin occupation coordinates, for the
strictly positive two slabs. This does not identify the path yet. -/
theorem original_two_spin_trace_change_frame {I : Type*} {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ u : SKFock.bathDomain Ω, (u:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g u=ell i • b i)
    {t s : ℝ} (ht : 0<t) (hs : 0<s) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    (∑' i,⟪b i,V s (SKFock.spinZ (V t (SKFock.spinZ (b i))))⟫_ℝ) =
      ∑' q : SKFock.Index J,⟪originalOccupationBasis q,
        V s (SKFock.spinZ (V t (SKFock.spinZ (originalOccupationBasis q))))⟫_ℝ := by
  intro V
  let Z : SKFock.Fock J→L[ℝ] SKFock.Fock J := SKFock.spinZ
  have hHS (r : ℝ) (hr : 0<r) : hsMass b (V r)≠⊤ := by
    simp only [V,spectralOrbit,max_eq_left hr.le,realSpectralHeat_basis_mass]
    have hS := SKFock.original_gibbs_summable Ω hΩ Γ g b ell hb (r+r) (add_pos hr hr)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hS]
    exact ENNReal.ofReal_ne_top
  have hHS' (r : ℝ) (hr : 0<r) : hsMass b ((V r).comp Z)≠⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hHS r hr))
      (hsMass_comp_right b (V r) Z)
  exact actual_hs_product_trace_basis_irrel b originalOccupationBasis ((V s).comp Z) ((V t).comp Z)
    (hHS' s hs) (hHS' t ht)

#print axioms original_fock_spin_series_all_vectors
#print axioms original_two_spin_actual_strong_expansion
#print axioms original_two_spin_trace_change_frame
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalTwoSlabMarkedAbsolute


noncomputable section
open Set Filter Finset
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit concatenation: two slabs preserve their own literal gap
indices and there is exactly one real readout mark between them. -/
def twoSlabLengths {T : Type*} (d e : ℕ→T) (n k : ℕ) : T :=
  if k≤n then d k else e (k-(n+1))

def twoSlabMarks (X Z : E→L[ℝ] E) (n k : ℕ) : E→L[ℝ] E :=
  if k=n+1 then Z else X

theorem twoSlab_clockSum (d e : ℕ→ℝ) (n m : ℕ) :
    orderedClockSum (twoSlabLengths d e n) (n+1+m)=orderedClockSum d n+orderedClockSum e m := by
  unfold orderedClockSum
  rw [show n+1+m+1=(n+1)+(m+1) by omega,Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp [twoSlabLengths,Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)]
  · apply Finset.sum_congr rfl
    intro i _
    have hh : ¬n+1+i≤n := by omega
    simp [twoSlabLengths,hh]

private theorem twoSlab_marked_prefix (D : ℝ→E→L[ℝ] E) (X Z : E→L[ℝ] E)
    (d e : ℕ→ℝ) (n k : ℕ) (hk : k≤n) :
    orderedMarkedWord D (twoSlabMarks X Z n) (twoSlabLengths d e n) k=
      orderedOperatorWord D X d k := by
  induction k with
  | zero => simp [orderedMarkedWord,orderedOperatorWord,twoSlabLengths]
  | succ k hk' =>
    have hkn : k≤n := by omega
    have hne : k+1≠n+1 := by omega
    simp only [orderedMarkedWord,orderedOperatorWord,twoSlabLengths,if_pos hk,
      twoSlabMarks,if_neg hne,hk' hkn]

/-- The unique interior mark is not an extra transverse flip. This
identity separates two independent calendar polymers with a literal
bounded mark at the common physical timestamp. -/
theorem twoSlab_marked_operator_word (D : ℝ→E→L[ℝ] E) (X Z : E→L[ℝ] E)
    (d e : ℕ→ℝ) (n m : ℕ) :
    orderedMarkedWord D (twoSlabMarks X Z n) (twoSlabLengths d e n) (n+1+m)=
      (orderedOperatorWord D X e m).comp (Z.comp (orderedOperatorWord D X d n)) := by
  induction m with
  | zero =>
    have hn : ¬n+1≤n := by omega
    change orderedMarkedWord D (twoSlabMarks X Z n) (twoSlabLengths d e n) (n+1)=_
    rw [orderedMarkedWord,orderedOperatorWord,twoSlabLengths,if_neg hn,
      Nat.sub_self,twoSlabMarks,if_pos rfl,twoSlab_marked_prefix D X Z d e n n le_rfl]
  | succ m hm =>
    have hne : n+1+m+1≠n+1 := by omega
    have hn : ¬n+1+m+1≤n := by omega
    have hsub : n+1+m+1-(n+1)=m+1 := by omega
    change orderedMarkedWord D (twoSlabMarks X Z n) (twoSlabLengths d e n) (n+1+m+1)=_
    rw [orderedMarkedWord,hm,orderedOperatorWord,twoSlabLengths,if_neg hn,hsub,twoSlabMarks,if_neg hne]
    rw [ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc]

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem originalCalendarWord_scalar_flip {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (d : ℕ→{t : ℝ // 0<t}) (u : SKFock.Fock J) (n : ℕ) :
    let D := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
    originalCalendarWord Ω g hΩ Γ d u n =
      Γ^n • orderedOperatorWord D originalPauliX (fun i => (d i:ℝ)) n u := by
  intro D
  have hD (i : ℕ) : D (d i) = realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
      (drivenEigenvalue_lower hΩ g) (d i).property.le := by
    simp only [D,spectralOrbit,max_eq_left (d i).property.le]
  induction n with
  | zero => rw [originalCalendarWord,orderedOperatorWord,hD,pow_zero,one_smul]
  | succ n hn =>
    simp only [originalCalendarWord,hn,←originalPauliX_action,map_smul,smul_smul,
      orderedOperatorWord,ContinuousLinearMap.comp_apply,hD,pow_succ]
    rw [mul_comm Γ]

omit [DecidableEq J] in
theorem original_twoSpinPins_as_variable_word {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (d e : ℕ→{t : ℝ // 0<t}) (n m : ℕ) (u : SKFock.Fock J) :
    let D := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
    let Z : SKFock.Fock J→L[ℝ] SKFock.Fock J := SKFock.spinZ
    originalTwoSpinPinWord hΩ Γ g d e n m u =
      Γ^(n+m) • orderedMarkedWord D (twoSlabMarks originalPauliX Z n)
        (twoSlabLengths (fun k => d k) (fun k => e k) n) (n+1+m) (Z u) := by
  intro D Z
  unfold originalTwoSpinPinWord
  rw [twoSlab_marked_operator_word]
  change originalCalendarWord Ω g hΩ Γ e
    (Z (originalCalendarWord Ω g hΩ Γ d (Z u) n)) m = _
  rw [originalCalendarWord_scalar_flip hΩ Γ g e,originalCalendarWord_scalar_flip hΩ Γ g d]
  simp only [map_smul,smul_smul,pow_add,ContinuousLinearMap.comp_apply]
  rw [mul_comm (Γ^m)]

theorem originalOccupation_spinZ {q : SKFock.Index J} :
    SKFock.spinZ (originalOccupationBasis q) = SKFock.spinSign q • originalOccupationBasis q := by
  rw [originalOccupationBasis_at]
  apply lp.ext
  funext p
  rw [SKFock.spinZ_at]
  change SKFock.spinSign p * (lp.single 2 q (1:ℝ) : SKFock.Fock J) p =
    SKFock.spinSign q * (lp.single 2 q (1:ℝ) : SKFock.Fock J) p
  by_cases hp : p=q
  · subst p
    rfl
  · simp [lp.single_apply,hp]

/-- True absolute canonical occupation trace of the two-spin word,
with both actual slab clocks and Γ powers retained for factorial
summation. The initial bounded spin insertion is diagonal in this
particular original basis. -/
theorem original_twoSpinPins_absolute {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (d e : ℕ→{t : ℝ // 0<t}) (n m : ℕ) :
    (∑' q : SKFock.Index J,ENNReal.ofReal
      |⟪originalOccupationBasis q,
        originalTwoSpinPinWord hΩ Γ g d e n m (originalOccupationBasis q)⟫_ℝ|) ≤
      ENNReal.ofReal
        (originalWordTraceCeiling Ω g (orderedClockSum (fun k=>d k) n+orderedClockSum (fun k=>e k) m)*
          ((n:ℝ)+(m:ℝ)+2)^Fintype.card J * |Γ|^(n+m)) := by
  let D := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
  let Y := ContinuousLinearMap.id ℝ (SKFock.Fock J)
  let z (k : ℕ) := twoSlabLengths d e n k
  let X := twoSlabMarks (originalPauliX : SKFock.Fock J→L[ℝ] SKFock.Fock J) SKFock.spinZ n
  let W := orderedMarkedWord D X (fun k => (z k:ℝ)) (n+1+m)
  have hz : (fun k => (z k:ℝ))=twoSlabLengths (fun k => (d k:ℝ)) (fun k => (e k:ℝ)) n := by
    funext k
    unfold z twoSlabLengths
    split <;> rfl
  have hclock := twoSlab_clockSum (fun k => (d k:ℝ)) (fun k => (e k:ℝ)) n m
  have hZ : ‖(SKFock.spinZ : SKFock.Fock J→L[ℝ] SKFock.Fock J)‖≤1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by
      simpa only [one_mul] using SKFock.spinZ_norm_le u)
  have hX (k : ℕ) : ‖X k‖≤1 := by
    unfold X twoSlabMarks
    split
    · exact hZ
    · exact originalPauliX_norm_le
  have hY : ‖Y‖≤1 := ContinuousLinearMap.norm_id_le
  have hB := actual_original_variable_mark_absolute_diagonal hΩ g z (n+1+m) X hX Y hY
    (originalOccupationBasis (J:=J))
  have hpoint (q : SKFock.Index J) :
      |⟪originalOccupationBasis q,originalTwoSpinPinWord hΩ Γ g d e n m (originalOccupationBasis q)⟫_ℝ| =
      |Γ|^(n+m)*|⟪originalOccupationBasis q,W (originalOccupationBasis q)⟫_ℝ| := by
    rw [original_twoSpinPins_as_variable_word hΩ Γ g d e n m]
    rw [originalOccupation_spinZ,←hz]
    simp only [map_smul,real_inner_smul_right,abs_mul,abs_pow]
    have hs : |SKFock.spinSign q|=1 := by unfold SKFock.spinSign; split <;> norm_num
    rw [hs,one_mul]
  simp_rw [hpoint,ENNReal.ofReal_mul (pow_nonneg (abs_nonneg Γ) _),ENNReal.tsum_mul_left]
  have hB' : (∑' q : SKFock.Index J,ENNReal.ofReal
      |⟪originalOccupationBasis q,W (originalOccupationBasis q)⟫_ℝ|)≤
      ENNReal.ofReal (originalWordTraceCeiling Ω g (orderedClockSum (fun k=>d k) n+orderedClockSum (fun k=>e k) m)*
        ((n:ℝ)+(m:ℝ)+2)^Fintype.card J) := by
    change _ ≤ _ at hB
    simp only [Y,ContinuousLinearMap.id_apply] at hB
    have hdim : (n:ℝ)+1+(m:ℝ)+1=(n:ℝ)+(m:ℝ)+2 := by ring
    simpa only [W,D,hz,hclock,Nat.cast_add,Nat.cast_one,hdim] using hB
  refine (mul_le_mul' le_rfl hB').trans_eq ?_
  rw [←ENNReal.ofReal_mul (pow_nonneg (abs_nonneg Γ) _)]
  congr 1
  ring

#print axioms twoSlab_marked_operator_word
#print axioms original_twoSpinPins_as_variable_word
#print axioms original_twoSpinPins_absolute
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalTwoSlabWordContinuity


noncomputable section
open Set Filter Finset MeasureTheory
open scoped InnerProductSpace Topology ENNReal

namespace SK.PhysicalRenewal.Mehl

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]

/-- The strong fixed word is jointly continuous in its declared gap list
and its input vector, on all real extensions of the two actual clocks. -/
theorem gapWord_varying_continuous {D : ℝ→E→L[ℝ] E} {X : E→L[ℝ] E}
    (hD : ∀ x,Continuous (fun t => D t x))
    (hLoc : ∀ t,∃ M : ℝ,∀ᶠ s in 𝓝 t,‖D s‖≤M)
    {x : P→E} (hx : Continuous x) (n : ℕ)
    {d : P→(Fin (n+1)→ℝ)} (hd : Continuous d) :
    Continuous (fun p => gapWord D X (x p) n (d p)) := by
  have heval {v : P→E} {r : P→ℝ} (hv : Continuous v) (hr : Continuous r) :
      Continuous (fun p => D (r p) (v p)) := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨M,hM⟩ := hLoc (r p)
    exact strong_eval_tendsto (hr.continuousAt.eventually hM)
      (fun y => ((hD y).comp hr).continuousAt) hv.continuousAt
  induction n with
  | zero => exact heval hx ((continuous_apply 0).comp hd)
  | succ n hn =>
    let a (p : P) (j : Fin (n+1)) := d p j.castSucc
    have ha : Continuous a := continuous_pi (fun j => (continuous_apply j.castSucc).comp hd)
    have hh := hn ha
    exact heval (X.continuous.comp hh) ((continuous_apply (Fin.last (n+1))).comp hd)

variable {J : Type*} [Fintype J]

/-- Genuine two true original spin readouts at time 0 and between the two
literal real strong calendar slabs. -/
def originalTwoSlabWord {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (x : SKFock.Fock J) (n m : ℕ) (d : Fin (n+1)→ℝ) (e : Fin (m+1)→ℝ) :
    SKFock.Fock J :=
  originalGapWord hΩ Γ g (SKFock.spinZ (originalGapWord hΩ Γ g (SKFock.spinZ x) n d)) m e

theorem original_twoSlabWord_continuous {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ)
    (g : J→ℝ) (x : SKFock.Fock J) (n m : ℕ) :
    Continuous (Function.uncurry (originalTwoSlabWord hΩ Γ g x n m)) := by
  have hx : Continuous (fun p : (Fin (n+1)→ℝ)×(Fin (m+1)→ℝ) =>
      SKFock.spinZ (originalGapWord hΩ Γ g (SKFock.spinZ x) n p.1)) :=
    SKFock.spinZ.continuous.comp ((originalGapWord_continuous hΩ Γ g (SKFock.spinZ x) n).comp continuous_fst)
  exact gapWord_varying_continuous (X:=Γ • originalPauliX) (originalDiagonalOrbit_continuous hΩ g)
    (originalDiagonalOrbit_loc hΩ g) hx m continuous_snd

theorem original_twoSlabWord_positive {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ)
    (g : J→ℝ) (x : SKFock.Fock J) (n m : ℕ) (d : Fin (n+1)→ℝ) (e : Fin (m+1)→ℝ)
    (hd : ∀j,0<d j) (he : ∀j,0<e j) :
    originalTwoSlabWord hΩ Γ g x n m d e =
      originalTwoSpinPinWord hΩ Γ g (extendPositiveClock d hd) (extendPositiveClock e he) n m x := by
  have hd' : (fun i : Fin (n+1) => (extendPositiveClock d hd i : ℝ)) = d :=
    funext (extendPositiveClock_apply d hd)
  have he' : (fun i : Fin (m+1) => (extendPositiveClock e he i : ℝ)) = e :=
    funext (extendPositiveClock_apply e he)
  have hFirst := originalGapWord_eq hΩ Γ g (extendPositiveClock d hd) (SKFock.spinZ x) n
  rw [hd'] at hFirst
  have hSecond := originalGapWord_eq hΩ Γ g (extendPositiveClock e he)
    (SKFock.spinZ (originalCalendarWord Ω g hΩ Γ (extendPositiveClock d hd) (SKFock.spinZ x) n)) m
  rw [he'] at hSecond
  unfold originalTwoSlabWord originalTwoSpinPinWord
  rw [hFirst,hSecond]

#print axioms gapWord_varying_continuous
#print axioms original_twoSlabWord_positive
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalIntegratedWordOperator


noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal

namespace SK.PhysicalRenewal.Mehl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem physicalGapIntegral_add (n : ℕ) (t : ℝ)
    {f g : (Fin (n+1)→ℝ)→E} (hf : Continuous f) (hg : Continuous g) :
    gapCalendarIntegral n t (fun d => f d+g d)=
      gapCalendarIntegral n t f+gapCalendarIntegral n t g := by
  let P := ContinuousLinearMap.fst ℝ E E
  let Q := ContinuousLinearMap.snd ℝ E E
  let B (d : Fin (n+1)→ℝ) := (f d,g d)
  have hB : Continuous B := hf.prodMk hg
  have hp := gapCalendarIntegral_mapL n t P hB
  have hq := gapCalendarIntegral_mapL n t Q hB
  have hx := gapCalendarIntegral_mapL n t (P+Q) hB
  change P (gapCalendarIntegral n t B)=gapCalendarIntegral n t f at hp
  change Q (gapCalendarIntegral n t B)=gapCalendarIntegral n t g at hq
  change (P+Q) (gapCalendarIntegral n t B)=gapCalendarIntegral n t (fun d => f d+g d) at hx
  rw [←hx,add_apply,hp,hq]

omit [CompleteSpace E] in
private theorem gapWord_vector_add (D : ℝ→E→L[ℝ] E) (X : E→L[ℝ] E)
    (x y : E) (n : ℕ) (d : Fin (n+1)→ℝ) :
    gapWord D X (x+y) n d=gapWord D X x n d+gapWord D X y n d := by
  induction n with
  | zero => simp only [gapWord,map_add]
  | succ n hn => simp only [gapWord,hn,map_add]

omit [CompleteSpace E] in
private theorem gapWord_vector_smul (D : ℝ→E→L[ℝ] E) (X : E→L[ℝ] E)
    (c : ℝ) (x : E) (n : ℕ) (d : Fin (n+1)→ℝ) :
    gapWord D X (c • x) n d=c • gapWord D X x n d := by
  induction n with
  | zero => simp only [gapWord,map_smul]
  | succ n hn => simp only [gapWord,hn,map_smul]

variable {J : Type*} [Fintype J]

/-- The actual n-th time-ordered original word, viewed as a genuine
bounded linear operator on the entire Fock space. This is a strong
Bochner integral, not a norm-continuity assumption at the heat seam. -/
def originalIntegratedWord {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ)
    (g : J→ℝ) (n : ℕ) {t : ℝ} (ht : 0≤t) : SKFock.Fock J→L[ℝ] SKFock.Fock J :=
  let A : SKFock.Fock J→ₗ[ℝ] SKFock.Fock J :=
    { toFun := fun x => gapCalendarIntegral n t (originalGapWord hΩ Γ g x n)
      map_add' := fun x y => by
        have h (d : Fin (n+1)→ℝ) :
            originalGapWord hΩ Γ g (x+y) n d =
              originalGapWord hΩ Γ g x n d+originalGapWord hΩ Γ g y n d :=
          gapWord_vector_add (originalDiagonalOrbit hΩ g) (Γ • originalPauliX) x y n d
        change gapCalendarIntegral n t (originalGapWord hΩ Γ g (x+y) n)=_
        rw [funext h]
        exact physicalGapIntegral_add n t (originalGapWord_continuous hΩ Γ g x n)
          (originalGapWord_continuous hΩ Γ g y n)
      map_smul' := fun c x => by
        have h (d : Fin (n+1)→ℝ) :
            originalGapWord hΩ Γ g (c • x) n d = c • originalGapWord hΩ Γ g x n d :=
          gapWord_vector_smul (originalDiagonalOrbit hΩ g) (Γ • originalPauliX) c x n d
        let L : SKFock.Fock J→L[ℝ] SKFock.Fock J := c • ContinuousLinearMap.id ℝ _
        change gapCalendarIntegral n t (originalGapWord hΩ Γ g (c • x) n)=_
        have he : originalGapWord hΩ Γ g (c • x) n=L ∘ originalGapWord hΩ Γ g x n := funext h
        rw [he]
        exact (gapCalendarIntegral_mapL n t L (originalGapWord_continuous hΩ Γ g x n)).symm }
  A.mkContinuous (Real.exp (physicalElastic Ω g*t)*|Γ|^n*orderedVolume n t) (fun x => by
    have h := gapCalendarIntegral_bound n ht
      (show 0≤Real.exp (physicalElastic Ω g*t)*‖x‖*|Γ|^n by positivity)
      (originalGapWord_continuous hΩ Γ g x n)
      (fun d hd hsum => by
        simpa only [hsum] using originalGapWord_vector_bound hΩ Γ g x n d hd)
    refine h.trans_eq ?_
    ring)

theorem originalIntegratedWord_apply {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ)
    (g : J→ℝ) (n : ℕ) {t : ℝ} (ht : 0≤t) (x : SKFock.Fock J) :
    originalIntegratedWord hΩ Γ g n ht x = gapCalendarIntegral n t (originalGapWord hΩ Γ g x n) :=
  rfl

theorem originalIntegratedWord_eq_dyson {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ)
    (g : J→ℝ) (n : ℕ) {t : ℝ} (ht : 0≤t) (x : SKFock.Fock J) :
    originalIntegratedWord hΩ Γ g n ht x =
      dysonWord (originalDiagonalOrbit hΩ g) (Γ • originalPauliX) x n t := by
  rw [originalIntegratedWord_apply]
  exact gapCalendarIntegral_eq_dyson (originalDiagonalOrbit_continuous hΩ g)
    (originalDiagonalOrbit_loc hΩ g) x n t

/-- The order of the two real time integrations exactly realizes the
strong operator product with the two genuine spin insertions. -/
theorem original_twoSlabCalendarIntegral_exact {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (n m : ℕ) {t s : ℝ} (ht : 0≤t) (hs : 0≤s)
    (u x : SKFock.Fock J) :
    twoSlabCalendarIntegral n m t s (fun d e => ⟪u,originalTwoSlabWord hΩ Γ g x n m d e⟫_ℝ) =
      ⟪u,originalIntegratedWord hΩ Γ g m hs
        (SKFock.spinZ (originalIntegratedWord hΩ Γ g n ht (SKFock.spinZ x)))⟫_ℝ := by
  let L : SKFock.Fock J→L[ℝ] ℝ := innerSL ℝ u
  let Z : SKFock.Fock J→L[ℝ] SKFock.Fock J := SKFock.spinZ
  let P : SKFock.Fock J→L[ℝ] SKFock.Fock J := originalIntegratedWord hΩ Γ g m hs
  let H := (L.comp P).comp Z
  have houter (d : Fin (n+1)→ℝ) :
      gapCalendarIntegral m s (fun e => ⟪u,originalTwoSlabWord hΩ Γ g x n m d e⟫_ℝ)=
        H (originalGapWord hΩ Γ g (SKFock.spinZ x) n d) := by
    let y := SKFock.spinZ (originalGapWord hΩ Γ g (SKFock.spinZ x) n d)
    change gapCalendarIntegral m s (L ∘ originalGapWord hΩ Γ g y m) = L (P y)
    rw [←gapCalendarIntegral_mapL m s L (originalGapWord_continuous hΩ Γ g y m)]
    rfl
  unfold twoSlabCalendarIntegral
  simp_rw [houter]
  change gapCalendarIntegral n t (H ∘ originalGapWord hΩ Γ g (SKFock.spinZ x) n)=_
  rw [←gapCalendarIntegral_mapL n t H (originalGapWord_continuous hΩ Γ g (SKFock.spinZ x) n)]
  rfl

#print axioms originalIntegratedWord_eq_dyson
#print axioms original_twoSlabCalendarIntegral_exact
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalContinuousForceTiltExact


noncomputable section
open Set Filter MeasureTheory Finset

namespace SK.PhysicalRenewal.Mehl
variable {m : ℕ}

/-- Exact actual scalar Gaussian force path at the true physical time
cells, with the continuous periodic force action and arbitrary signed
tests of the actual endpoint coordinates. -/
theorem actual_calendar_continuous_force_tilt {Ω : ℝ} (hΩ : 0<Ω)
    (d f : Fin (m+1)→ℝ) (hd : ∀ j,0<d j) (F : (Fin (m+1)→ℝ)→ℝ) :
    let z := actualCalendarForceShift Ω d f
    let e := finRotate (m+1)
    (∫ x,F x*∏ j,drivenKernel Ω (d j) (f j) (x j) (x (e j))) =
      Real.exp ((∑ i,∑ j,f i*f j*actualContinuousGreenBlock Ω d i j)/2)*
        ∫ x,F (x+z)*∏ j,kernel Ω (d j) (x j) (x (e j)) := by
  rw [actual_continuous_influence hΩ d f hd]
  exact actual_calendar_force_tilt hΩ d f hd F

/-- Genuine periodic Green coupling of a physical interval to an actual
clock endpoint, taking the correct unwrapped orientation inside the cell. -/
def actualEndpointContinuousCovariance (Ω : ℝ) (d : Fin (m+1)→ℝ)
    (i j : Fin (m+1)) : ℝ :=
  if i=j then
    ∫ u in 0..d i,loopGreen Ω (∑ k,d k) u
  else
    ∫ u in 0..d i,loopGreen Ω (∑ k,d k) (actualRootedTime d i j-u)

private theorem actual_time_integral_interpolate {Ω t : ℝ} (hΩ : 0<Ω) (a b : ℝ) :
    (∫ v in 0..t,bridgeLeft Ω t v*a+bridgeRight Ω t v*b) =
      integratedEndpointCoefficient Ω t*(a+b) := by
  have hcL : Continuous (bridgeLeft Ω t) := by unfold bridgeLeft; fun_prop
  have hcR : Continuous (bridgeRight Ω t) := by unfold bridgeRight; fun_prop
  have hl : IntervalIntegrable (fun v => bridgeLeft Ω t v*a) volume 0 t :=
    (hcL.mul continuous_const).intervalIntegrable _ _
  have hr : IntervalIntegrable (fun v => bridgeRight Ω t v*b) volume 0 t :=
    (hcR.mul continuous_const).intervalIntegrable _ _
  have h := bridge_endpoint_interpolation_integral hΩ (t:=t)
  rw [intervalIntegral.integral_add hl hr,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,h.1,h.2,integratedEndpointCoefficient]
  ring

theorem actual_endpoint_continuous_covariance {Ω : ℝ} (hΩ : 0<Ω)
    (d : Fin (m+1)→ℝ) (hd : ∀i,0<d i) (i j : Fin (m+1)) :
    let G := fun a b => loopGreen Ω (∑ k,d k) (actualRootedTime d a b)
    actualEndpointContinuousCovariance Ω d i j =
      integratedEndpointCoefficient Ω (d i)*(G i j+G (finRotate (m+1) i) j) := by
  intro G
  by_cases h : i=j
  · subst j
    have h0 : actualRootedTime d i i=0 := (actualRootedPeriodicClock d i).start
    have h1 : G (finRotate (m+1) i) i=loopGreen Ω (∑ k,d k) (d i) := by
      unfold G
      rw [actualRootedGreen_symmetric Ω d (finRotate (m+1) i) i,
        actualRootedGreen_step_target,h0,zero_add]
    rw [actualEndpointContinuousCovariance,if_pos rfl,h1]
    have hG0 : G i i=loopGreen Ω (∑ k,d k) 0 := by unfold G; rw [h0]
    rw [hG0,←actual_time_integral_interpolate hΩ]
    apply intervalIntegral.integral_congr
    intro u _
    simpa only [zero_add] using
      continuous_non_crossing_green (β:=∑ k,d k) hΩ (hd i) 0 u
  · rw [actualEndpointContinuousCovariance,if_neg h]
    unfold G
    rw [actualRootedTime_step_root d h,←actual_time_integral_interpolate hΩ]
    exact intervalIntegral.integral_congr (fun u _ =>
      continuous_non_crossing_green_reverse hΩ (hd i) (actualRootedTime d i j) u)

/-- The actual signed Gaussian endpoint displacement is the literal
convolution of the continuous periodic kernel with the physical
stepwise force; interval bridges contribute no artificial endpoint term. -/
theorem actual_endpoint_shift_from_continuous_force {Ω : ℝ} (hΩ : 0<Ω)
    (d f : Fin (m+1)→ℝ) (hd : ∀i,0<d i) (j : Fin (m+1)) :
    actualCalendarForceShift Ω d f j =
      ∑ i,f i*actualEndpointContinuousCovariance Ω d i j := by
  let a := actualCalendarEdgeLoad Ω d f
  let e := finRotate (m+1)
  let G (i : Fin (m+1)) (j : Fin (m+1)) :=
    loopGreen Ω (∑ k,d k) (actualRootedTime d i j)
  change (∑ i,(a i+a (e.symm i))*G i j)=_
  have hsum : (∑ i,a (e.symm i)*G i j)=∑ i,a i*G (e i) j := by
    apply Finset.sum_equiv e.symm (by simp)
    intro i _
    rw [Equiv.apply_symm_apply]
  simp_rw [add_mul,Finset.sum_add_distrib,hsum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_endpoint_continuous_covariance hΩ d hd i j]
  unfold a actualCalendarEdgeLoad integratedEndpointCoefficient e G
  ring

#print axioms actual_calendar_continuous_force_tilt
#print axioms actual_endpoint_shift_from_continuous_force
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalPhysicalMarkedCoefficient


noncomputable section
open Set Filter Finset MeasureTheory
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem original_marked_basis_place (s : Bool) (q : J→ℕ) :
    originalSpinPlace s (lp.single 2 q 1) = originalOccupationBasis (s,q) := by
  rw [originalOccupationBasis_at]
  apply lp.ext
  funext r
  rcases r with ⟨r,p⟩
  by_cases hr : r=s
  · subst r
    simp [originalSpinPlace_at,Pi.single_apply]
  · simp [originalSpinPlace_at,hr]

/-- The actual signed physical readout weight at the two frozen marks,
integrated only over the exact closed Cartesian oscillator coordinates.
This definition has no spectral implication or abstract Marked premise. -/
def originalTwoSlabPhysicalCoefficient {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (n m : ℕ) (d : Fin (n+1)→ℝ) (e : Fin (m+1)→ℝ) : ℝ :=
  if hd : ∀i,0<d i then if he : ∀i,0<e i then
    let d' := extendPositiveClock d hd
    let e' := extendPositiveClock e he
    let a (j : J) := min (physicalCalendarRate hΩ d' n j) (physicalCalendarRate hΩ e' m j)
    have ha (j : J) : 0<a j :=
      lt_min (physicalCalendarRate_pos hΩ d' n j) (physicalCalendarRate_pos hΩ e' m j)
    have hD (j : J) (k : ℕ) (hk : k≤n) : a j≤diagRate (Ω j) (d' k)/8 :=
      (min_le_left _ _).trans (physicalCalendarRate_bound hΩ d' n j k hk)
    have hE (j : J) (k : ℕ) (hk : k≤m) : a j≤diagRate (Ω j) (e' k)/8 :=
      (min_le_right _ _).trans (physicalCalendarRate_bound hΩ e' m j k hk)
    let A := Γ^n*Real.exp ((∑ k∈range (n+1), (d' k : ℝ))*zeroPoint Ω)
    let B := Γ^m*Real.exp ((∑ k∈range (m+1), (e' k : ℝ))*zeroPoint Ω)
    ∑ s : Bool, if s=spinAfter s (n+m) then
      (physicalSpinSign s*physicalSpinSign (spinAfter s n)*A*B) *
        ∫ x,∫ y,(physicalCalendarKernel hΩ g (spinAfter s n) e' a ha m hE).value y x *
          (physicalCalendarKernel hΩ g s d' a ha n hD).value x y
    else 0
  else 0 else 0

/-- The signed two-pin physical weight is exactly the literal original
strong word trace on each pair of positive calendar slabs. -/
theorem originalTwoSlabTrace_eq_physical {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (n m : ℕ) (d : Fin (n+1)→ℝ) (e : Fin (m+1)→ℝ)
    (hd : ∀i,0<d i) (he : ∀i,0<e i) :
    (∑' q : SKFock.Index J,⟪originalOccupationBasis q,originalTwoSlabWord hΩ Γ g
      (originalOccupationBasis q) n m d e⟫_ℝ) =
      originalTwoSlabPhysicalCoefficient hΩ Γ g n m d e := by
  let d' := extendPositiveClock d hd
  let e' := extendPositiveClock e he
  let F (q : SKFock.Index J) :=
    ⟪originalOccupationBasis q,originalTwoSpinPinWord hΩ Γ g d' e' n m (originalOccupationBasis q)⟫_ℝ
  have h := original_twoSpinPins_absolute hΩ Γ g d' e' n m
  have hF : Summable F := by
    have hn : (∑' q,ENNReal.ofReal |F q|)≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have hg := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hn)
    apply Summable.of_norm
    simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_ofReal (abs_nonneg _),
      Real.norm_eq_abs] using hg
  simp_rw [original_twoSlabWord_positive hΩ Γ g _ n m d e hd he]
  change (∑' q,F q)=_
  rw [hF.tsum_prod,tsum_fintype,originalTwoSlabPhysicalCoefficient,dif_pos hd,dif_pos he]
  let a (j : J) := min (physicalCalendarRate hΩ d' n j) (physicalCalendarRate hΩ e' m j)
  have ha (j : J) : 0<a j :=
    lt_min (physicalCalendarRate_pos hΩ d' n j) (physicalCalendarRate_pos hΩ e' m j)
  have hD (j : J) (k : ℕ) (hk : k≤n) : a j≤diagRate (Ω j) (d' k)/8 :=
    (min_le_left _ _).trans (physicalCalendarRate_bound hΩ d' n j k hk)
  have hE (j : J) (k : ℕ) (hk : k≤m) : a j≤diagRate (Ω j) (e' k)/8 :=
    (min_le_right _ _).trans (physicalCalendarRate_bound hΩ e' m j k hk)
  obtain ⟨U,hU⟩ := finiteMode_spatial_unitary hΩ
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [F,←original_marked_basis_place s]
  exact original_two_spin_pin_closed_trace hΩ Γ g d' e' n m s a ha hD hE U hU

#print axioms originalTwoSlabTrace_eq_physical
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalPhysicalSpinCyclicTrace


noncomputable section
open Set Filter Finset MeasureTheory
open scoped InnerProductSpace Topology ENNReal lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] [DecidableEq J]

open SKFock

/-- Unnormalized physical two-spin record with the two actual real time
intervals t and s. The time-ordered spin calendars and oscillator coordinates
are integrated without reset and without any fictitious spin controls. -/
def actualPhysicalTwoSpinRaw {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ) (t s : ℝ) : ℝ :=
  ∑' p : ℕ×ℕ, twoSlabCalendarIntegral p.1 p.2 t s
    (originalTwoSlabPhysicalCoefficient hΩ Γ g p.1 p.2)

private theorem abs_real_summable {I : Type*} {f : I→ℝ} {M : ℝ}
    (h : (∑' q,ENNReal.ofReal |f q|)≤ENNReal.ofReal M) : Summable f := by
  have hn : (∑' q,ENNReal.ofReal |f q|)≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hg := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hn)
  apply Summable.of_norm
  simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_ofReal (abs_nonneg _),
    Real.norm_eq_abs] using hg

/-- Actual original cyclic Z–Z spectrum at two strictly positive real times
is precisely the signed physical closed Gaussian spin record. Both sides
use the full Hamiltonian and untruncated occupation space. -/
theorem original_actual_physical_spin_cyclic_trace {I : Type*} {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ u : SKFock.bathDomain Ω, (u:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g u=ell i • b i)
    {t s : ℝ} (ht : 0<t) (hs : 0<s) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    (∑' i,⟪b i,V s (SKFock.spinZ (V t (SKFock.spinZ (b i))))⟫_ℝ) =
      actualPhysicalTwoSpinRaw hΩ Γ g t s := by
  classical
  intro V
  let A : HilbertBasis (SKFock.Index J) ℝ (SKFock.Fock J) := originalOccupationBasis
  let D := originalDiagonalOrbit hΩ g
  let Z : SKFock.Fock J→L[ℝ] SKFock.Fock J := SKFock.spinZ
  let C := originalWordTraceCeiling Ω g (t+s)
  let W (p : ℕ×ℕ) := C*((p.1:ℝ)+(p.2:ℝ)+2)^Fintype.card J*|Γ|^(p.1+p.2)
  let F (p : ℕ×ℕ) (q : SKFock.Index J) (d : Fin (p.1+1)→ℝ) (e : Fin (p.2+1)→ℝ) :=
    ⟪A q,originalTwoSlabWord hΩ Γ g (A q) p.1 p.2 d e⟫_ℝ
  let v (p : ℕ×ℕ) (q : SKFock.Index J) := twoSlabCalendarIntegral p.1 p.2 t s (F p q)
  have hC : 0≤C := originalWordTraceCeiling_nonneg hΩ g (add_pos ht hs)
  have hW (p : ℕ×ℕ) : 0≤W p := by unfold W; positivity
  have hF (p : ℕ×ℕ) (q : SKFock.Index J) : Continuous (Function.uncurry (F p q)) :=
    (innerSL ℝ (A q)).continuous.comp (original_twoSlabWord_continuous hΩ Γ g (A q) p.1 p.2)
  have hp (p : ℕ×ℕ) (d : Fin (p.1+1)→ℝ) (e : Fin (p.2+1)→ℝ)
      (hd : ∀j,0<d j) (htd : (∑ j,d j)=t) (he : ∀j,0<e j) (hse : (∑ j,e j)=s) :
      (∑' q,ENNReal.ofReal |F p q d e|)≤ENNReal.ofReal (W p) := by
    have hh := original_twoSpinPins_absolute hΩ Γ g (extendPositiveClock d hd) (extendPositiveClock e he) p.1 p.2
    have hY (q : SKFock.Index J) : F p q d e =
        ⟪A q,originalTwoSpinPinWord hΩ Γ g (extendPositiveClock d hd) (extendPositiveClock e he)
          p.1 p.2 (A q)⟫_ℝ := by
      unfold F
      rw [original_twoSlabWord_positive hΩ Γ g _ p.1 p.2 d e hd he]
    simp_rw [hY]
    simpa only [extendPositiveClock_clockSum,htd,hse,A,C,W] using hh
  have hvBound (p : ℕ×ℕ) : (∑' q,ENNReal.ofReal |v p q|)≤
      ENNReal.ofReal (C*((p.1:ℝ)+(p.2:ℝ)+2)^Fintype.card J*
        (((|Γ| * t)^p.1/(p.1.factorial:ℝ))*((|Γ| * s)^p.2/(p.2.factorial:ℝ)))) := by
    have hiv := twoSlabCalendarIntegral_absolute_sum p.1 p.2 ht hs (hW p) (F p) (hF p) (hp p)
    change (∑' q,ENNReal.ofReal |v p q|)≤_ at hiv
    refine hiv.trans_eq ?_
    rw [orderedVolume_factorial,orderedVolume_factorial,mul_pow,mul_pow]
    unfold W
    rw [pow_add]
    congr 1
    ring
  obtain ⟨hAbs,hSwap⟩ := marked_trace_exchange v (Fintype.card J) hC
    (mul_nonneg (abs_nonneg Γ) ht.le) (mul_nonneg (abs_nonneg Γ) hs.le) hvBound
  have hRaw : Summable (fun p : (ℕ×ℕ)×SKFock.Index J => v p.1 p.2) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hAbs)
  have hRaw' : Summable (fun p : SKFock.Index J×(ℕ×ℕ) => v p.2 p.1) :=
    (Equiv.prodComm (SKFock.Index J) (ℕ×ℕ)).summable_iff.mpr hRaw
  have hvPhys (p : ℕ×ℕ) :
      (∑' q,v p q)=twoSlabCalendarIntegral p.1 p.2 t s
        (originalTwoSlabPhysicalCoefficient hΩ Γ g p.1 p.2) := by
    let G (r : Finset (SKFock.Index J)) (d : Fin (p.1+1)→ℝ) (e : Fin (p.2+1)→ℝ) :=
      ∑ q∈r,F p q d e
    have hG (r : Finset (SKFock.Index J)) : Continuous (Function.uncurry (G r)) :=
      continuous_finsetSum _ (fun q _ => hF p q)
    have hbG (r : Finset (SKFock.Index J)) (d : Fin (p.1+1)→ℝ) (e : Fin (p.2+1)→ℝ)
        (hd : ∀j,0<d j) (htd : (∑ j,d j)=t) (he : ∀j,0<e j) (hse : (∑ j,e j)=s) :
        ‖G r d e‖≤W p := by
      rw [Real.norm_eq_abs]
      apply (Finset.abs_sum_le_sum_abs (fun q => F p q d e) r).trans
      apply (ENNReal.ofReal_le_ofReal_iff (hW p)).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => abs_nonneg (F p q d e))]
      exact (ENNReal.sum_le_tsum r).trans (hp p d e hd htd he hse)
    have hDCT := twoSlabCalendarIntegral_tendsto p.1 p.2 ht hs (hW p) G
      (originalTwoSlabPhysicalCoefficient hΩ Γ g p.1 p.2) hG hbG
      (fun d e hd htd he hse => by
        rw [←originalTwoSlabTrace_eq_physical hΩ Γ g p.1 p.2 d e hd he]
        exact (abs_real_summable (hp p d e hd htd he hse)).hasSum)
    have hfin (r : Finset (SKFock.Index J)) :
        twoSlabCalendarIntegral p.1 p.2 t s (G r)=∑ q∈r,v p q :=
      twoSlabCalendarIntegral_finset_sum r p.1 p.2 t s (F p) (fun q _ => hF p q)
    simp_rw [hfin] at hDCT
    exact tendsto_nhds_unique (hRaw.prod_factor p).hasSum hDCT
  have hvDiag (q : SKFock.Index J) :
      ⟪A q,V s (Z (V t (Z (A q))))⟫_ℝ=∑' p,v p q := by
    let x := A q
    let L : SKFock.Fock J→L[ℝ] ℝ := innerSL ℝ x
    let Short (n : ℕ) := originalIntegratedWord hΩ Γ g n ht.le
    let Long (m : ℕ) := originalIntegratedWord hΩ Γ g m hs.le
    let Eval := (L.comp (V s)).comp Z
    have hshort : V t (Z x)=∑' n,Short n (Z x) := by
      simp_rw [Short,originalIntegratedWord_eq_dyson]
      exact original_fock_spin_series_all_vectors hΩ Γ g b ell hb ht.le (Z x)
    have hsumShort : Summable (fun n=>Short n (Z x)) := by
      simp_rw [Short,originalIntegratedWord_apply]
      exact originalGapWord_integral_summable hΩ Γ g (Z x) ht.le
    change Eval (V t (Z x))=_
    rw [hshort,Eval.map_tsum hsumShort,(hRaw'.prod_factor q).tsum_prod]
    apply tsum_congr
    intro n
    let y := Z (Short n (Z x))
    have hlong : V s y=∑' m,Long m y := by
      simp_rw [Long,originalIntegratedWord_eq_dyson]
      exact original_fock_spin_series_all_vectors hΩ Γ g b ell hb hs.le y
    have hsumLong : Summable (fun m=>Long m y) := by
      simp_rw [Long,originalIntegratedWord_apply]
      exact originalGapWord_integral_summable hΩ Γ g y hs.le
    change L (V s y)=_
    rw [hlong,L.map_tsum hsumLong]
    apply tsum_congr
    intro m
    exact (original_twoSlabCalendarIntegral_exact hΩ Γ g n m ht.le hs.le x x).symm
  rw [original_two_spin_trace_change_frame hΩ Γ g b ell hb ht hs]
  change (∑' q,⟪A q,V s (Z (V t (Z (A q))))⟫_ℝ) = _
  simp_rw [hvDiag]
  rw [hSwap]
  exact tsum_congr hvPhys

/-- Both numerator and denominator use the same exact original
Hamiltonian and the same closed physical calendar law; no reset or
renormalized model is inserted. The marked cut is strictly interior. -/
theorem original_actual_normalized_physical_spin_lag {I : Type*} {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ u : SKFock.bathDomain Ω, (u:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g u=ell i • b i)
    {t s : ℝ} (ht : 0<t) (hs : 0<s) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    ((∑' i,⟪b i,V s (SKFock.spinZ (V t (SKFock.spinZ (b i))))⟫_ℝ)/
      (∑' i,Real.exp (-(t+s)*ell i))) =
        actualPhysicalTwoSpinRaw hΩ Γ g t s/
          (∑' n,gapCalendarIntegral n (t+s) (closedPhysicalGapCoefficient hΩ Γ g n)) := by
  dsimp only
  rw [original_actual_physical_spin_cyclic_trace hΩ Γ g b ell hb ht hs,
    original_actual_physical_partition hΩ Γ g b ell hb (add_pos ht hs)]

omit [Fintype J] [DecidableEq J] in
theorem original_spinZ_square (x : SKFock.Fock J) : SKFock.spinZ (SKFock.spinZ x)=x := by
  apply lp.ext
  funext q
  simp only [SKFock.spinZ_at]
  have h : SKFock.spinSign q*SKFock.spinSign q=1 := by
    unfold SKFock.spinSign
    split <;> norm_num
  rw [←mul_assoc,h,one_mul]

/-- The physical folded-clock spin response uses the same closed
calendar normalization, with the exact coincident-pin value at lag zero. -/
def actualPhysicalCenteredSpinLag {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (β u : ℝ) : ℝ :=
  let p := ∑' n,gapCalendarIntegral n β (closedPhysicalGapCoefficient hΩ Γ g n)
  if |u|=0 then p/p else actualPhysicalTwoSpinRaw hΩ Γ g |u| (β-|u|)/p

theorem original_actual_folded_clock_spin_lag {I : Type*} {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g x=ell i • b i)
    {β u : ℝ} (hβ : 0<β) (hu : |u|≤β/2) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    ((∑' i,⟪b i,V (β-|u|) (SKFock.spinZ (V |u| (SKFock.spinZ (b i))))⟫_ℝ)/
      (∑' i,Real.exp (-β*ell i))) =
      actualPhysicalCenteredSpinLag hΩ Γ g β u := by
  intro V
  unfold actualPhysicalCenteredSpinLag
  by_cases h : |u|=0
  · simp only [h,sub_zero,if_true,V,spectralOrbit_zero,original_spinZ_square]
    have hZ : (∑' i,⟪b i,spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb) β (b i)⟫_ℝ) =
        ∑' i,Real.exp (-β*ell i) := by
      simpa only [spectralOrbit,max_eq_left hβ.le] using
        spectral_heat_real_partition b b ell (originalEigenvalue_floor hΩ Γ g b ell hb) hβ.le
    rw [hZ,original_actual_physical_partition hΩ Γ g b ell hb hβ]
  · rw [if_neg h]
    have ht : 0 < |u| := lt_of_le_of_ne (abs_nonneg u) (Ne.symm h)
    have hs : 0 < β - |u| := by linarith
    have htime : |u|+(β-|u|)=β := by ring
    simpa only [V,htime] using original_actual_normalized_physical_spin_lag hΩ Γ g b ell hb ht hs

#print axioms original_actual_physical_spin_cyclic_trace
#print axioms original_actual_normalized_physical_spin_lag
#print axioms original_actual_folded_clock_spin_lag
end SK.PhysicalRenewal.Mehl
