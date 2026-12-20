module

public import SKPhysical19
public import SKR102ActualFixedMarkedFoldedCap

@[expose] public section

set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

/- Adapted from SKR102Pass17SameXRightSecant -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace SK

/-- The actual fixed-mark cap is sufficient on the closed physical clock.
The same optimizer `Y` determines the dyad at external mark `K` and the
corrected pricing field `shiftedMark … K Y`. No auxiliary selected-array
law or transfer of a putative common top to another sampler is needed. -/
def R102SameXScalarCap {β : ℝ} (Γ : ℝ) (hb : 0 < β) (K Y : Kern)
    (H : ℝ → ℝ) : Prop :=
  ∃ (α : ProbabilityMeasure ↥Band) (z : ↥Band),
    AdmissibleTop hb Y α.toMeasure z ∧
    continuumPrice Γ β (shiftedMark (β^2/4) K Y) α.toMeasure =
      physicalF Γ β (shiftedMark (β^2/4) K Y) ∧
    ∀ t ∈ Icc (0 : ℝ) β, z.val ≤ H t

/-- Compatibility with the narrower exact Primal midpoint output when the
literal same folded H already has the checked midpoint minimum. -/
theorem r102_same_x_interval_cap_of_midpoint {Γ β : ℝ} (hb : 0 < β)
    {K Y : Kern} {H : ℝ → ℝ}
    (minimum : ∀ t ∈ Icc (0 : ℝ) β, H (β/2) ≤ H t)
    (cap : ∃ (α : ProbabilityMeasure ↥Band) (z : ↥Band),
      AdmissibleTop hb Y α.toMeasure z ∧
      continuumPrice Γ β (shiftedMark (β^2/4) K Y) α.toMeasure =
        physicalF Γ β (shiftedMark (β^2/4) K Y) ∧ z.val ≤ H (β/2)) :
    R102SameXScalarCap Γ hb K Y H := by
  obtain ⟨α,z,ha,hp,hz⟩ := cap
  exact ⟨α,z,ha,hp,fun t ht=>hz.trans (minimum t ht)⟩

/-- This final pressure client needs only the actual folded clock and the
same-X priced interval cap; it does not reconstruct either object. -/
theorem r102_pass17_center_of_same_x_scalar_cap {Γ β : ℝ} (hb : 0 < β)
    {K Y : Kern} {H : ℝ → ℝ} (clock : RayClock β H Y 1)
    (cap : R102SameXScalarCap Γ hb K Y H) :
    RayMarkedCenter Γ hb K Y := by
  obtain ⟨α,z,ha,hp,hz⟩ := cap
  refine ⟨H,α,z,clock,ha.1,ha.2.1,hp,?_⟩
  intro t
  let v := β * Int.fract (t/β)
  have hv : v ∈ Icc (0 : ℝ) β :=
    ⟨mul_nonneg hb.le (Int.fract_nonneg _),
      mul_le_of_le_one_right hb.le (Int.fract_lt_one _).le⟩
  have e : v + ((⌊t/β⌋ : ℤ) : ℝ) * β = t := by
    dsimp [v]
    rw [mul_comm β _, ← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hb.ne']
  have et : H t = H v := by
    rw [← e]
    exact (clock.period.int_mul ⌊t/β⌋) v
  exact (hz v hv).trans_eq et.symm

/-- One and the same sampled physical center at each selected positive
generic mark. An interval cap can be furnished directly by the 1×1
Hankel minor of the actual same-sample residual H−s and z≤s, or by
the actual Primal midpoint cap plus the exact folded minimum. -/
def R102SameXScalarCapFamily {β : ℝ} (Γ : ℝ) (hb : 0 < β) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0 < ε →
    ∃ L, PositiveHarmonics hb ε L ∧
      let K := u • probeMark hb w + L
      ∃ Y ∈ optimizerSet β (physicalF Γ β) K,
        ∃ H, RayClock β H Y 1 ∧ R102SameXScalarCap Γ hb K Y H

theorem r102_pass17_same_x_cap_to_attachment {Γ β : ℝ} (hb : 0 < β)
    (caps : R102SameXScalarCapFamily Γ hb) : RayAttachment Γ hb := by
  intro w hw
  filter_upwards [caps w hw] with u f ε he
  obtain ⟨L,l,Y,yo,H,clock,cap⟩ := f ε he
  exact ⟨L,l,Y,yo,r102_pass17_center_of_same_x_scalar_cap hb clock cap⟩

/-- The precise signed positive-oscillator right step used by Pass17.
Existing checked current inequalities compare with the exact canonical
base D, the ε auxiliaries are removed at fixed u, and only then is u
chosen small. The strict row bound remains at this physical β. -/
theorem r102_pass17_printed_secant_of_same_x_cap_family {Γ β : ℝ}
    (hg : 0 < Γ) (hb : 0 < β) {C : ℝ → ℝ} {D : Kern}
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (caps : R102SameXScalarCapFamily Γ hb) : SecantUpper Γ hb D :=
  r102_original_printed_right_secant hg.le hb d
    (marked17_generic_input hg hb ref base χ1 (r102_pass17_same_x_cap_to_attachment hb caps))

end SK
end


/- Adapted from SKR102Pass17SameXPrimalSelectedRight -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace SK

/-- Exact law inputs at the chosen external K. The two-replica
static bound stays at this K for all tolerances. The restoration
witness on one original retained weak law uses a common conditional
bias τ for all its group sizes and all words (inside its final field). -/
def R102SameXPrimalLawInputs {Γ β : ℝ} (hg : 0 < Γ) (hb : 0 < β) (K : Kern) : Prop :=
  RayPhysicalStatic Γ β K ∧
  ∃ (N : ℕ → ℕ) (i : ∀ k, Fin (N k)) (ρ : ProbabilityMeasure CloneRetained) (j : ℕ),
    Tendsto N atTop atTop ∧
    Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 K (i k)) atTop (𝓝 ρ) ∧
    (∀ᵐ x ∂ρ.toMeasure, ∀ l m : ℕ, l ≠ m →
      x.1 (l,m) = cloneStaticProjection hb (x.1 (l,m))) ∧
    R102PrimalMarkedThermalWords (Γ:=Γ) hb K ρ j

def R102SameXPrimalCapInputs {Γ β : ℝ} (hg : 0 < Γ) (hb : 0 < β) (K : Kern) : Prop :=
  positiveClock K ∧ R102MarkedFiniteHalfReflection Γ β 0 K ∧
    R102SameXPrimalLawInputs hg hb K

/-- This is the separate existing physical clock obligation, stated only
for the unique selected phase and its actual stationary representative.
The conclusion cannot use a newly chosen row with the same midpoint. -/
def R102SameXActualClockInput {Γ β : ℝ} (_hb : 0 < β) (K : Kern) : Prop :=
  ∀ Y ∈ optimizerSet β (physicalF Γ β) K,
    (∀ Z ∈ optimizerSet β (physicalF Γ β) K, Z = Y) →
    ∀ (F : C(AddCircle (1 : ℝ),ℝ)), (∀ v,F (-v) = F v) →
      ((fun v : ℝ×ℝ => F ((v.2 : AddCircle (1 : ℝ))-(v.1 : AddCircle (1 : ℝ)))) =ᵐ[clock2] Y) →
      RayClock β (r102MarkedOrdinaryLag β F) Y 1

/-- After Marked Selection and the original retained-law witnesses,
force same Y and the same F by destructing the actual unique optimizer
packet once. Cavity prices and caps α at its exact X; no new construction
of RayPhysicalStatic, the clock, finite volume, or common τ occurs here. -/
theorem r102_pass17_same_x_cap_of_actual_selected_phase {Γ β : ℝ}
    (hg : 0 < Γ) (hb : 0 < β) {K : Kern}
    (phase : R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb K)
    (primal : R102SameXPrimalCapInputs hg hb K)
    (clock : R102SameXActualClockInput (Γ:=Γ) hb K) :
    ∃ Y ∈ optimizerSet β (physicalF Γ β) K,
      ∃ H, RayClock β H Y 1 ∧ R102SameXScalarCap Γ hb K Y H := by
  obtain ⟨Y,hY,uniq,_derivative,⟨F,hEven,hF⟩,_tube,_corrected⟩ := phase
  obtain ⟨hp,hRP,hStatic,N,i,ρ,j,hN,hρ,hOff,hThermal⟩ := primal
  obtain ⟨α,z,hTop,hPrice,_hMid,hFloor,_hBound⟩ :=
    r102_actual_fixed_marked_folded_cap hg hb hp hRP N hN i hρ uniq F hEven hF
      hOff hStatic j hThermal
  exact ⟨Y,hY,r102MarkedOrdinaryLag β F,clock Y hY uniq F hEven hF,α,z,hTop,hPrice,hFloor⟩

/-- Actual chosen-family interface: the phase and the same retained law
and clock all concern the *chosen* auxiliary perturbation L. The primal
law is not required to work at every hypothetical perturbation. -/
theorem r102_pass17_printed_secant_of_actual_selected_primal_family {Γ β : ℝ}
    (hg : 0 < Γ) (hb : 0 < β) {C : ℝ → ℝ} {D : Kern}
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (family : ∀ w : ℝ, 0 < w → ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0 < ε →
      ∃ L, PositiveHarmonics hb ε L ∧
        let K := u • probeMark hb w + L
        R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb K ∧
          R102SameXPrimalCapInputs hg hb K ∧ R102SameXActualClockInput (Γ:=Γ) hb K) :
    SecantUpper Γ hb D := by
  apply r102_pass17_printed_secant_of_same_x_cap_family hg hb ref base χ1 d
  intro w hw
  filter_upwards [family w hw] with u f ε he
  obtain ⟨L,hL,phase,primal,clock⟩ := f ε he
  exact ⟨L,hL,r102_pass17_same_x_cap_of_actual_selected_phase hg hb phase primal clock⟩

end SK

end

/- Adapted from SKR102Pass17RayClockFromSameCap -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace SK

/-- Pure conversion, on this exact stationary circle F. The checked
retained |F|≤1 bound supplies the upper half of RayClock's interval.
The actual same-X scalar cap supplies the lower half: an admissible
top is nonnegative and is bounded by this same H on the full circle.
Continuity/evenness on AddCircle are inherited, not new hypotheses on
a different physical lag. -/
theorem r102_pass17_RayClock_of_same_x_cap {Γ β : ℝ} (hb : 0 < β) {K Y : Kern}
    (F : C(AddCircle (1 : ℝ), ℝ)) (hEven : ∀ v, F (-v) = F v)
    (rep : (fun v : ℝ×ℝ => F ((v.2 : AddCircle (1 : ℝ))-(v.1 : AddCircle (1 : ℝ)))) =ᵐ[clock2] Y)
    (hBound : ∀ t ∈ Icc (0 : ℝ) 1, |F (t : AddCircle (1 : ℝ))| ≤ 1)
    (cap : R102SameXScalarCap Γ hb K Y (r102MarkedOrdinaryLag β F)) :
    RayClock β (r102MarkedOrdinaryLag β F) Y 1 := by
  let H := r102MarkedOrdinaryLag β F
  have per : Function.Periodic H β := by
    intro t
    unfold H r102MarkedOrdinaryLag
    rw [show (t+β)/β=t/β+1 by rw [add_div, div_self hb.ne'],
      AddCircle.coe_add_period (1 : ℝ)]
  have even : Function.Even H := by
    intro t
    unfold H r102MarkedOrdinaryLag
    rw [neg_div, AddCircle.coe_neg, hEven]
  obtain ⟨α,z,ha,_hp,hz⟩ := cap
  have z0 : 0 ≤ z.val := (ha.2.1 z ha.1).1
  refine ⟨(r102_marked_ordinary_lag_cont β F).measurable,per,even,?_,?_⟩
  · intro t
    let v := β * Int.fract (t/β)
    have hv : v ∈ Icc (0 : ℝ) β :=
      ⟨mul_nonneg hb.le (Int.fract_nonneg _),
        mul_le_of_le_one_right hb.le (Int.fract_lt_one _).le⟩
    have e : v + ((⌊t/β⌋ : ℤ) : ℝ) * β = t := by
      dsimp [v]
      rw [mul_comm β _, ← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hb.ne']
    have et : H t = H v := by
      rw [← e]
      exact (per.int_mul ⌊t/β⌋) v
    have bv : |H v| ≤ 1 :=
      hBound (v/β) ⟨div_nonneg hv.1 hb.le,(div_le_one hb).mpr hv.2⟩
    change H t ∈ Icc (0 : ℝ) 1
    rw [et]
    exact ⟨z0.trans (hz v hv),(abs_le.mp bv).2⟩
  · filter_upwards [rep] with v hv
    have ev := r102_marked_circle_lag_on_square hb F hEven v.1 v.2
    change H (β*(v.1-v.2))=Y v
    rw [mul_sub]
    have ea : H (β*v.1-β*v.2) = H |β*v.1-β*v.2| := by
      rcases le_total 0 (β*v.1-β*v.2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,even]
    exact ea.trans (ev.trans hv)

end SK

end

/- Adapted from SKR102Pass17ActualSelectedRayClockJoin -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace SK

/-- Consume the actual phase and the physical Primal packet once.
Cavity's exact priced interval cap is used twice only as the SAME
proof term: to establish positivity for the clock and to feed the
right-secant pressure theorem. No independent `RayClock` datum. -/
theorem r102_pass17_same_x_cap_and_clock_of_actual_primal {Γ β : ℝ}
    (hg : 0 < Γ) (hb : 0 < β) {K : Kern}
    (phase : R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb K)
    (primal : R102SameXPrimalCapInputs hg hb K) :
    ∃ Y ∈ optimizerSet β (physicalF Γ β) K,
      ∃ H, RayClock β H Y 1 ∧ R102SameXScalarCap Γ hb K Y H := by
  obtain ⟨Y,hY,uniq,_derivative,⟨F,hEven,hF⟩,_tube,_corrected⟩ := phase
  obtain ⟨hp,hRP,hStatic,N,i,ρ,j,hN,hρ,hOff,hThermal⟩ := primal
  obtain ⟨α,z,hTop,hPrice,_hMid,hFloor,b⟩ :=
    r102_actual_fixed_marked_folded_cap hg hb hp hRP N hN i hρ uniq F hEven hF
      hOff hStatic j hThermal
  have cap : R102SameXScalarCap Γ hb K Y (r102MarkedOrdinaryLag β F) :=
    ⟨α,z,hTop,hPrice,hFloor⟩
  exact ⟨Y,hY,r102MarkedOrdinaryLag β F,
    r102_pass17_RayClock_of_same_x_cap hb F hEven hF b cap,cap⟩

/-- Actual same-X family to the signed positive-probe upper secant.
The marked clock is a result of the same hypotheses, not a separate
assumption. The unmarked canonical D/ref/base/strict row remain exact
inputs; no Γ-interchange or new scalar static/thermal proof is used. -/
theorem r102_pass17_printed_secant_of_actual_primal_family {Γ β : ℝ}
    (hg : 0 < Γ) (hb : 0 < β) {C : ℝ → ℝ} {D : Kern}
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (family : ∀ w : ℝ, 0 < w → ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0 < ε →
      ∃ L, PositiveHarmonics hb ε L ∧
        let K := u • probeMark hb w + L
        R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb K ∧ R102SameXPrimalCapInputs hg hb K) :
    SecantUpper Γ hb D := by
  apply r102_pass17_printed_secant_of_same_x_cap_family hg hb ref base χ1 d
  intro w hw
  filter_upwards [family w hw] with u f ε he
  obtain ⟨L,hL,phase,primal⟩ := f ε he
  exact ⟨L,hL,r102_pass17_same_x_cap_and_clock_of_actual_primal hg hb phase primal⟩

end SK

end

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
variable {Γ β u w α : ℝ} {K Y L D : Kern} {C : ℝ→ℝ}

/-- Fix the genuine oscillator bath before extracting the physical array.
The last spin is exactly the one used in the deleted-site construction. -/
structure Sampled (hg : 0<Γ) (hb : 0<β) (u w α : ℝ) where
  L : Kern
  harm : PositiveHarmonics hb α L
  phase : R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb (u • probeMark hb w+L)
  cone : positiveClock (u • probeMark hb w+L)
  rp : R102MarkedFiniteHalfReflection Γ β 0 (u • probeMark hb w+L)
  M : ℕ→ℕ
  mono : StrictMono M
  ρ : ProbabilityMeasure CloneRetained
  weak : Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 (u • probeMark hb w+L)
    (lastSpin (M k))) atTop (𝓝 ρ)

variable {hg : 0<Γ} {hb : 0<β}

theorem exists_sampled (hg : 0<Γ) (hb : 0<β) (hu : 0<u) (hw : 0<w) (hα : 0<α) :
    Nonempty (Sampled hg hb u w α) := by
  obtain ⟨L,p,f⟩ := actual_positive_phase hg hb hu hw hα
  let K := u • probeMark hb w+L
  obtain ⟨M,ρ,m,t⟩ := clone_original_retained_extract hg.le hb Nat.succ
    (fun _=>0) (fun _=>K) lastSpin (cloneMarkJumpCost Γ β 0 K) (fun _=>le_rfl)
  exact ⟨⟨L,p,f,marked_positive hb hw hu p,marked_reflection hg.le hb hw hu p,M,m,ρ,t⟩⟩

def sample (hg : 0<Γ) (hb : 0<β) (hu : 0<u) (hw : 0<w) (hα : 0<α) :
    Sampled hg hb u w α := Classical.choice (exists_sampled hg hb hu hw hα)

namespace Sampled
variable (s : Sampled hg hb u w α)

def mark := u • probeMark hb w+s.L

theorem volumes : Tendsto (fun k=>s.M k+1) atTop atTop :=
  tendsto_atTop_mono (fun _=>Nat.le_succ _) s.mono.tendsto_atTop

/-- Literal thermal producer input at this single weak limit. The
off-diagonal event is derived from finite-volume suppression. -/
theorem clock (static : RayPhysicalStatic Γ β s.mark) :
    ∃ H : ℝ→ℝ, Continuous H ∧ Function.Periodic H β ∧ Function.Even H ∧
      (∀ t,|H t|≤1) ∧ ∀ᵐ x ∂s.ρ.toMeasure,
        R102MarkedRetainedClock hb x (fun _=>H) := by
  obtain ⟨_,_,F,_,_,_,_,c,p,e,b,_,_,_,h⟩ := signed_selection hg.le hb s.phase
  exact ⟨lag β F,c,p,e,b,(h _ s.volumes (fun k=>lastSpin (s.M k)) s.ρ s.weak).2 static⟩

theorem primal (static : RayPhysicalStatic Γ β s.mark)
    {j : ℕ} (thermal : R102PrimalMarkedThermalWords (Γ:=Γ) hb s.mark s.ρ j) :
    R102SameXPrimalCapInputs hg hb s.mark :=
  ⟨s.cone,s.rp,static,_,(fun k=>lastSpin (s.M k)),s.ρ,j,s.volumes,s.weak,
    common_static hg.le hb static s.volumes (fun k=>lastSpin (s.M k)) s.weak,thermal⟩

theorem center (static : RayPhysicalStatic Γ β s.mark)
    {j : ℕ} (thermal : R102PrimalMarkedThermalWords (Γ:=Γ) hb s.mark s.ρ j) :
    ∃ Y∈optimizerSet β (physicalF Γ β) s.mark,RayMarkedCenter Γ hb s.mark Y := by
  obtain ⟨Y,y,H,h,c⟩ :=
    r102_pass17_same_x_cap_and_clock_of_actual_primal hg hb s.phase (s.primal static thermal)
  exact ⟨Y,y,r102_pass17_center_of_same_x_scalar_cap hb h c⟩

end Sampled
end SK.Slab19
end

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
variable {Γ β u w α : ℝ} {D : Kern} {C : ℝ→ℝ}
  {hg : 0<Γ} {hb : 0<β}

/-- Smallness is imposed on the total original oscillator budget. The
support top, strict slope, true Gibbs concentration and proximity estimate
all refer to the same diagonal and corrected field. -/
theorem Sampled.quantitative (s : Sampled hg hb u w α) (hu : 0<u)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t)<1)
    (sm : (∫ t in 0..β,C t)*(β*(2/β^2*(u+α))) < (1-(∫ t in 0..β,C t))^2)
    (static : RayPhysicalStatic Γ β s.mark)
    {j : ℕ} (thermal : R102PrimalMarkedThermalWords (Γ:=Γ) hb s.mark s.ρ j) :
    let χ := ∫ t in 0..β,C t
    ∃ Y∈optimizerSet β (physicalF Γ β) s.mark,
      let X := shiftedMark (β^2/4) s.mark Y
      diagonalTube Γ β s.mark Y ∧
      (∀ x∈s.ρ.toMeasure.support,∀ l,x.1 (l,l)=Y) ∧
      β*‖Y-D‖^2 ≤ χ*(β*(2/β^2*(u+α)))/(1-χ) ∧
      ∃ (H : ℝ→ℝ) (ν : ProbabilityMeasure ↥Band) (z : ↥Band) (U : ℝ),
        RayClock β H Y 1 ∧ AdmissibleTop hb Y ν.toMeasure z ∧
        continuumPrice Γ β X ν.toMeasure=physicalF Γ β X ∧
        z.val=0 ∧ 0≤U ∧ U<1 ∧
        ∀ y, β*deriv (printedTerminalMean Γ β X z.val) y ≤ U := by
  intro χ
  obtain ⟨Y,d,c⟩ := s.center static thermal
  obtain ⟨Y',_,uniq,_,_,tube,_⟩ := s.phase
  have eq := uniq Y d
  subst Y'
  have χ0 : 0 ≤ χ := intervalIntegral.integral_nonneg hb.le (fun t _ => (ref.bound t).1)
  obtain ⟨B,b⟩ := ray_total_clock hb w hu.le s.harm
  have v := mul_le_mul_of_nonneg_left (ray_mass_cap hb b) χ0
  have near := (ray_total_mark_bound hg hb ref base χ1 d c b (v.trans_lt sm)).trans
    (div_le_div_of_nonneg_right v (sub_nonneg.mpr χ1.le))
  obtain ⟨H,ν,z,h,l,r,price,floor⟩ := c
  have p := ray_admissible hg.le hb d h l r floor
  obtain ⟨_,a,o,k,e⟩ := ray_same_law_slope hg hb ref base χ1 d p price h b floor (v.trans_lt sm)
  refine ⟨Y,d,tube,?_,near,H,ν,z,_,h,p,price,e,a,o,k⟩
  intro x hx j
  exact uniq _ (r102_original_retained_marked_support_optimizer hg.le hb s.mark _
    s.volumes (fun l=>lastSpin (s.M l)) s.weak hx j)

end SK.Slab19
end

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
variable {Γ β u w α : ℝ} {D : Kern} {C : ℝ→ℝ} {hg : 0<Γ} {hb : 0<β}

/-- Only the chosen weak limit is needed, at one coordinate. Arbitrarily
small auxiliary budgets suffice for each sufficiently small fixed probe. -/
def chosenInputs (hg : 0<Γ) (hb : 0<β) : Prop :=
  ∀ w, ∀ hw : 0<w, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ hu : 0<u, ∀ ε>0,
    ∃ (α : ℝ) (hα : 0<α), α<ε ∧
      let s := sample hg hb hu hw hα
      RayPhysicalStatic Γ β s.mark ∧
        ∃ j, R102PrimalMarkedThermalWords (Γ:=Γ) hb s.mark s.ρ j

theorem chosen_attachment (data : chosenInputs hg hb) :
    RayAttachment Γ hb := by
  intro w hw
  filter_upwards [data w hw,self_mem_nhdsWithin] with u h hu
  intro ε hε
  obtain ⟨α,hα,small,S,j,t⟩ := h hu ε hε
  let s := sample hg hb (show 0<u from hu) hw hα
  refine ⟨s.L,?_,s.center S t⟩
  obtain ⟨d,f,r,e,v,l,q⟩ := s.harm
  exact ⟨d.trans small,f,r,e,v,l.trans small,q⟩

theorem chosen_secant (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t)<1) (d : D∈optimizerSet β (physicalF Γ β) 0)
    (data : chosenInputs hg hb) : SecantUpper Γ hb D :=
  r102_original_printed_right_secant hg.le hb d
    (marked17_generic_input hg hb ref base χ1 (chosen_attachment data))

/-- Direct plug-in at the last-spin type. The thermal construction is
supplied with the actual marked clock, including its off-diagonal part.
No site relabeling and no additional static limit are required. -/
theorem chosen_inputs_of_producers
    (fixed : ∀ (a f : ℕ→ℝ), (∀ k,0<a k) → (∀ k,0<f k) → Summable a →
      RayPhysicalStatic Γ β (∑' k,a k • probeMark hb (f k)))
    (words : ∀ (K : Kern) (M : ℕ→ℕ) (ρ : ProbabilityMeasure CloneRetained),
      Tendsto M atTop atTop →
      Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 K (lastSpin (M k))) atTop (𝓝 ρ) →
      R102MarkedFiniteHalfReflection Γ β 0 K →
      ∀ H : CloneRetained→ℕ→ℝ→ℝ, (∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (H x)) →
        ∀ j,R102PrimalMarkedThermalWords (Γ:=Γ) hb K ρ j) :
    chosenInputs hg hb := by
  intro w hw
  apply Eventually.of_forall
  intro u hu ε hε
  let s := sample hg hb hu hw (half_pos hε)
  obtain ⟨a,f,_,_,ha,hf,v,_,e⟩ := marked_series hb hw hu s.harm
  have S : RayPhysicalStatic Γ β s.mark := by
    simpa only [e,Sampled.mark] using fixed a f ha hf v
  obtain ⟨H,_,_,_,_,r⟩ := s.clock S
  exact ⟨ε/2,half_pos hε,half_lt_self hε,S,0,
    words s.mark s.M s.ρ s.mono.tendsto_atTop s.weak s.rp (fun _ _=>H) r 0⟩

end SK.Slab19
end
