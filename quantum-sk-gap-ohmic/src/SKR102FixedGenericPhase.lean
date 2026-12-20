module

public import SKR102OriginalMarkedStationarityJoin
public import SKR102CorrectedPhaseOptimizerIdentification
public import SKProbeRemoval

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set AddCircle Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

local instance r102FixedGenericPeriod : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- At a stationary lag representative the *actual* two-clock oscillator
 observable is exactly the normalized Haar pairing on one lag. -/
theorem r102_fixed_generic_lag_pairing {β w : ℝ} (hb : 0<β) (hw : 0<w)
    (F : C(R102UnitCircle,ℝ)) {Y : Kern}
    (hY : (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y) :
    oscProbe β Y w = ∫ v,F v*r102CircleFolded β w v ∂haarAddCircle := by
  let P : C(R102UnitCircle,ℝ) := ⟨fun v=>F v*r102CircleFolded β w v,
    F.continuous.mul (r102_circle_folded_cont β w)⟩
  let A := fun v : ℝ×ℝ=>P ((v.2:R102UnitCircle)-(v.1:R102UnitCircle))
  have cA : Continuous A := P.continuous.comp
    (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd).sub
      ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst))
  have iA : Integrable A clock2 := tame_int ⟨cA.measurable,‖P‖,fun v=>by
    simpa only [←Real.norm_eq_abs] using
      (ContinuousMap.norm_coe_le_norm P ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))⟩
  have he : oscProbe β Y w=∫ v,A v ∂clock2 := by
    apply integral_congr_ae
    filter_upwards [ae_clock,hY] with v hv hy
    have hh : |v.2-v.1|≤1 := abs_le.mpr ⟨by linarith [hv.1.2,hv.2.1],by linarith [hv.1.1,hv.2.2]⟩
    have e : r102CircleFolded β w ((v.2:R102UnitCircle)-(v.1:R102UnitCircle))=
        oscillator β w v := by
      rw [←AddCircle.coe_sub,r102_circle_folded_unsigned β w hh,oscillator,abs_of_pos hw,
        ←mul_sub,abs_mul,abs_of_pos hb,abs_sub_comm]
    change oscillator β w v * Y v = F _ * r102CircleFolded β w _
    rw [e,←hy,mul_comm]
  have row (s : ℝ) : (∫ t,A (s,t) ∂clock)=∫ v,P v ∂haarAddCircle := by
    rw [r102_scalar_clock_to_haar (fun t=>P (t-(s:R102UnitCircle)))]
    exact integral_sub_right_eq_self P (s:R102UnitCircle)
  rw [he,integral_prod A iA]
  simp only [row,integral_const,probReal_univ,one_smul]
  rfl

/-- Equality on all actual oscillator observables is enough for continuous
 *even stationary* phase representatives. It is not enough for an arbitrary dyad. -/
theorem r102_fixed_generic_even_lag_separation {β : ℝ} (hb : 0<β)
    {Y Z : Kern} (F G : C(R102UnitCircle,ℝ))
    (fY : (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y)
    (gZ : (fun v : ℝ×ℝ=>G ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Z)
    (fe : ∀ v,F (-v)=F v) (ge : ∀ v,G (-v)=G v)
    (eq : ∀ w>0,oscProbe β Y w=oscProbe β Z w) : Y=Z := by
  let D := F-G
  have h (w : ℝ) (hw : 0<w) : (∫ v,D v*r102CircleFolded β w v ∂haarAddCircle)=0 := by
    have e := eq w hw
    rw [r102_fixed_generic_lag_pairing hb hw F fY,r102_fixed_generic_lag_pairing hb hw G gZ] at e
    change (∫ v,(F v-G v)*r102CircleFolded β w v ∂haarAddCircle)=0
    simp_rw [sub_mul]
    have intT (T : C(R102UnitCircle,ℝ)) :
        Integrable (fun v=>T v*r102CircleFolded β w v) (haarAddCircle (T:=1)) :=
      (T.continuous.mul (r102_circle_folded_cont β w)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (intT F) (intT G),e,sub_self]
  have half (r : ℝ) (hr : r∈Icc (0:ℝ) (1/2)) : F (r:R102UnitCircle)=G (r:R102UnitCircle) := by
    have q := r102_oscillator_weighted_rows_force_even_diff hb D h r hr
    change (F _-G _)+(F (-_)-G (-_))=0 at q
    rw [fe,ge] at q
    linarith only [q]
  have allv (v : R102UnitCircle) : F v=G v := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective v
    let d := Int.fract x
    have hd : (d:R102UnitCircle)=(x:R102UnitCircle) := AddCircle.coe_fract x
    rw [←hd]
    by_cases h : d≤1/2
    · exact half d ⟨Int.fract_nonneg _,h⟩
    · have hr : 1-d ∈ Icc (0:ℝ) (1/2) := by
        have hh := Int.fract_lt_one x
        constructor <;> linarith
      have hc : ((1-d:ℝ):R102UnitCircle)=-(d:R102UnitCircle) := by
        rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
      simpa only [hc,fe,ge] using half (1-d) hr
  apply Lp.ext
  filter_upwards [fY,gZ] with v hy hz
  exact hy.symm.trans ((allv _).trans hz)

/-- A continuous actual-optimizer representative is supplied separately
from the finite trace input. Neither may be replaced by a trial diagonal. -/
def R102FixedGenericActualRepresentatives (Γ β : ℝ) (K : Kern) : Prop :=
  ∀ Y∈optimizerSet β (physicalF Γ β) K, ∃ H : C(R102UnitCircle×R102UnitCircle,ℝ),
    (∀ s t,H (s,t)=H (t,s)) ∧
    (fun v : ℝ×ℝ=>H ((v.1:R102UnitCircle),(v.2:R102UnitCircle)))=ᵐ[clock2] Y

/-- Extract the actual even stationary lag, retaining its identity as the
 very same maximizing dyad. This is an application of the existing trace receiver. -/
theorem r102_fixed_generic_even_representative {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {K Y : Kern} (gen : CommonProbes β (physicalF Γ β) K)
    (mode : R102OriginalPresentModesWithFiniteTrace Γ β hb K)
    (rep : R102FixedGenericActualRepresentatives Γ β K)
    (y : Y∈optimizerSet β (physicalF Γ β) K) :
    ∃ F : C(R102UnitCircle,ℝ), (∀ v,F (-v)=F v) ∧
      (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y := by
  obtain ⟨H,sym,Hrep⟩ := rep Y y
  have h := (r102_original_genuine_marked_optimizer_stationary_of_interval_trace
    hg hb gen y mode H Hrep sym).1
  let F := H.comp ⟨fun v:R102UnitCircle=>(0,v),continuous_const.prodMk continuous_id⟩
  refine ⟨F,fun v=>?_,Hrep.mono (fun v e=>(h _ _).symm.trans e)⟩
  change H (0,-v)=H (0,v)
  calc
    _ = H (v,0) := by simpa only [zero_sub] using (h v 0).symm
    _ = H (0,v) := sym v 0

/-- Fixed generic positive mark: all genuine maximizers coincide in Hilbert
 norm, not merely on the stationary probes. No zero-strength limit is taken. -/
theorem r102_fixed_generic_optimizer_unique {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {K Y Z : Kern} (gen : CommonProbes β (physicalF Γ β) K)
    (mode : R102OriginalPresentModesWithFiniteTrace Γ β hb K)
    (rep : R102FixedGenericActualRepresentatives Γ β K)
    (y : Y∈optimizerSet β (physicalF Γ β) K) (z : Z∈optimizerSet β (physicalF Γ β) K) :
    Y=Z := by
  obtain ⟨F,fe,fY⟩ := r102_fixed_generic_even_representative hg hb gen mode rep y
  obtain ⟨G,ge,gZ⟩ := r102_fixed_generic_even_representative hg hb gen mode rep z
  exact r102_fixed_generic_even_lag_separation hb F G fY gZ fe ge (fun w _=>gen Y y Z z w)

/-- Original tilted Gibbs measure: full dyad-norm exponential concentration
 around a *single* genuine physical optimizer outside small disorder sets,
 simultaneously sufficient for all unit-norm Hilbert tests (even nonstationary). -/
theorem r102_fixed_generic_actual_full_dyad_concentration {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {K : Kern} (gen : CommonProbes β (physicalF Γ β) K)
    (mode : R102OriginalPresentModesWithFiniteTrace Γ β hb K)
    (rep : R102FixedGenericActualRepresentatives Γ β K) :
    ∃ Y∈optimizerSet β (physicalF Γ β) K,
      (∀ Z∈optimizerSet β (physicalF Γ β) K,Z=Y) ∧
      ∀ r>0, ∃ (δ C : ℝ) (B : ∀ n,Set (Sample n)),
        0<δ ∧ 0<C ∧ SmallEvent disorder B ∧ ∀ᶠ n in atTop,∀ g∉B n,
        (tiltedPathLaw Γ β K g).real {p | r≤‖Qblock β p-Y‖} ≤ C*Real.exp (-(n*δ)) := by
  obtain ⟨Y,y⟩ := all_marks_attain hg hb (physicalF_exact hg hb) K
  have uq := fun Z (z : Z∈optimizerSet β (physicalF Γ β) K)=>
    r102_fixed_generic_optimizer_unique hg hb gen mode rep z y
  refine ⟨Y,y,uq,?_⟩
  intro r hr
  obtain ⟨δ,C,B,hd,hC,hB,he⟩ := marked_tube hg hb (physicalF_exact hg hb) K r hr
  refine ⟨δ,C,B,hd,hC,hB,?_⟩
  filter_upwards [he] with n hn
  intro g hgb
  have := tilted_prob hg hb K g
  apply le_trans (measureReal_mono _ (measure_ne_top _ _)) (hn g hgb)
  intro p hp Z z
  rw [uq Z z,dist_eq_norm]
  exact hp

#print axioms r102_fixed_generic_lag_pairing
#print axioms r102_fixed_generic_even_lag_separation
#print axioms r102_fixed_generic_even_representative
#print axioms r102_fixed_generic_optimizer_unique
#print axioms r102_fixed_generic_actual_full_dyad_concentration
end SK
