module

public import SKR102FoldedRowsEvenLag

@[expose] public section


noncomputable section
open MeasureTheory Filter Set AddCircle Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

local instance r102CirclePositiveSelect : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Literal missing physical input: the actual finite normalized two-slab
temperature trace inequality for the specified present oscillator mode.
The static term changes only this mode's calibrated strength squared. -/
def R102OriginalTwoSlabPressureBound (Γ β : ℝ) (hb : 0<β) (B : Kern)
    (a w b : ℝ) : Prop :=
  ∀ᶠ ε : ℝ in 𝓝 0, ∀ᶠ n in atTop,
    physicalPressure n Γ β (B+r102OscModMark hb a w ε (r102IntervalModulation 0 b)
      (r102_interval_modulation_tame 0 b))-
      physicalPressure n Γ β (B+a • probeMark hb w) ≤
    ∑ i,r102IntervalSlabWeights 0 b i *
      (physicalPressure n Γ β
        (B+a • probeMark hb w+
          r102StaticOscModOffset a (r102IntervalSlabValues 0 b i) ε • probeMark hb w)-
      physicalPressure n Γ β (B+a • probeMark hb w))

/-- Exactly one countable dense family of actually present positive
oscillators, each decomposed out of the same original generic mark.
This is not permission to vary an arbitrary direction at zero strength. -/
structure R102OriginalPresentModesWithFiniteTrace (Γ β : ℝ) (hb : 0<β) (K : Kern) where
  freq : ℕ→ℝ
  strength : ℕ→ℝ
  other : ℕ→Kern
  freq_pos : ∀ i, 0<freq i
  str_pos : ∀ i, 0<strength i
  same_mark : ∀ i, K=other i+strength i • probeMark hb (freq i)
  positive_dense : Ioi (0:ℝ) ⊆ closure (range freq)
  actual_trace : ∀ i, ∀ b∈Icc (0:ℝ) 1,
    R102OriginalTwoSlabPressureBound Γ β hb (other i) (strength i) (freq i) b

/-- The exact unit-clock even-lag conclusion after all actual folded
frequency rows agree.  The phase representative has not been assumed
stationary; only symmetry of the same dyad is used. -/
theorem r102_original_ring_stationary_of_dense_rows {β : ℝ} (hb : 0<β)
    (H : C(R102UnitCircle×R102UnitCircle,ℝ)) (hsym : ∀ s t,H (s,t)=H (t,s))
    {ω : ℕ→ℝ} (hdense : Ioi (0:ℝ) ⊆ closure (range ω))
    (hrows : ∀ i,∀ s : R102UnitCircle,
      (∫ v,H (s,s+v)*r102CircleFolded β (ω i) v ∂haarAddCircle) =
        ∫ v,H (0,v)*r102CircleFolded β (ω i) v ∂haarAddCircle) :
    ∀ s t : R102UnitCircle,H (s,t)=H (0,t-s) := by
  have hhalf (s : R102UnitCircle) (r : ℝ) (hr : r∈Icc (0:ℝ) (1/2)) :
      H (s,s+(r:R102UnitCircle))+H (s,s-(r:R102UnitCircle))=
      H (0,(r:R102UnitCircle))+H (0,-(r:R102UnitCircle)) := by
    let D : C(R102UnitCircle,ℝ) := ⟨fun v=>H (s,s+v)-H (0,v),
      (H.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))).sub
        (H.continuous.comp (continuous_const.prodMk continuous_id))⟩
    let J := fun w : ℝ=>∫ v,D v*r102CircleFolded β w v ∂haarAddCircle
    have jc : Continuous J := by
      suffices q : Continuous (fun w : ℝ=>∫ v in (univ : Set R102UnitCircle),
          D v*r102CircleFolded β w v ∂haarAddCircle) by simpa using q
      apply continuous_parametric_integral_of_continuous _ isCompact_univ
      exact (D.continuous.comp continuous_snd).mul
        ((r102_thermal_joint_cont β).comp
          (continuous_fst.prodMk (continuous_const.mul continuous_snd.norm)))
    have hJ (w : ℝ) (hw : 0<w) : J w=0 := by
      have hS : range ω ⊆ {w | J w=0} := by
        rintro _ ⟨i,rfl⟩
        have ia : Integrable (fun v=>H (s,s+v)*r102CircleFolded β (ω i) v)
            (haarAddCircle (T:=1)) := by
          apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
          exact (H.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))).mul
            (r102_circle_folded_cont β (ω i))
        have iz : Integrable (fun v=>H (0,v)*r102CircleFolded β (ω i) v)
            (haarAddCircle (T:=1)) := by
          apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
          exact (H.continuous.comp (continuous_const.prodMk continuous_id)).mul
            (r102_circle_folded_cont β (ω i))
        change (∫ v,(H (s,s+v)-H (0,v))*r102CircleFolded β (ω i) v ∂haarAddCircle)=0
        simp_rw [sub_mul]
        rw [integral_sub ia iz,hrows i s,sub_self]
      exact closure_minimal hS (isClosed_eq jc continuous_const) (hdense hw)
    have d := r102_oscillator_weighted_rows_force_even_diff hb D hJ r hr
    change H (s,s+(r:R102UnitCircle))-H (0,(r:R102UnitCircle))+
      (H (s,s+ -(r:R102UnitCircle))-H (0,-(r:R102UnitCircle)))=0 at d
    rwa [←sub_eq_add_neg,sub_add_sub_comm,sub_eq_zero] at d
  have hall (s : R102UnitCircle) (v : ℝ) :
      H (s,s+(v:R102UnitCircle))+H (s,s-(v:R102UnitCircle))=
      H (0,(v:R102UnitCircle))+H (0,-(v:R102UnitCircle)) := by
    let d := Int.fract v
    have hd : (d:R102UnitCircle)=(v:R102UnitCircle) := AddCircle.coe_fract v
    rw [←hd]
    by_cases h : d≤1/2
    · exact hhalf s d ⟨Int.fract_nonneg _,h⟩
    · have hr : 1-d ∈ Icc (0:ℝ) (1/2) := by
        have hh := Int.fract_lt_one v
        constructor <;> linarith
      have hc : ((1-d:ℝ):R102UnitCircle)=-(d:R102UnitCircle) := by
        rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
      have g := hhalf s (1-d) hr
      rw [hc,←sub_eq_add_neg,sub_neg_eq_add,neg_neg,add_comm (H (s,_)),
        add_comm (H (0,_))] at g
      exact g
  let C : C(R102UnitCircle×R102UnitCircle,ℂ) := ⟨fun v=>H v,Complex.continuous_ofReal.comp H.continuous⟩
  have he : ∀ᵐ v : ℝ ∂volume, ∃ c : ℂ,∀ s : R102UnitCircle,
      C (s,s+(v:R102UnitCircle))+C (s-(v:R102UnitCircle),s)=c := by
    apply ae_of_all
    intro v
    refine ⟨(H (0,(v:R102UnitCircle)):ℂ)+(H (0,-(v:R102UnitCircle)):ℂ),fun s=>?_⟩
    change (H (s,s+(v:R102UnitCircle)):ℂ)+(H (s-(v:R102UnitCircle),s):ℂ)=_
    rw [hsym (s-(v:R102UnitCircle)) s,←Complex.ofReal_add,←Complex.ofReal_add,
      hall s v]
  intro s t
  exact Complex.ofReal_injective (r102_even_lag_identity_implies_stationarity C he s t)

/-- Analytic manuscript join on the *genuine* same-mark optimized
dyad. The original finite trace input is named, and the optimizer's
continuous symmetric actual representative is required explicitly.
No appeal to a pre-selected stationary phase. -/
theorem r102_original_genuine_marked_optimizer_stationary_of_interval_trace
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {K Y : Kern}
    (hGen : CommonProbes β (physicalF Γ β) K)
    (hOpt : Y∈optimizerSet β (physicalF Γ β) K)
    (m : R102OriginalPresentModesWithFiniteTrace Γ β hb K)
    (H : C(R102UnitCircle×R102UnitCircle,ℝ))
    (hY : (fun v : ℝ×ℝ=>H ((v.1:R102UnitCircle),(v.2:R102UnitCircle)))=ᵐ[clock2] Y)
    (hsym : ∀ s t,H (s,t)=H (t,s)) :
    (∀ s t : R102UnitCircle,H (s,t)=H (0,t-s)) ∧
      ∃ F : C(R102UnitCircle,ℝ),
        (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y := by
  have rows (i : ℕ) : ∀ s : R102UnitCircle,
      (∫ v,H (s,s+v)*r102CircleFolded β (m.freq i) v ∂haarAddCircle) =
        ∫ v,H (0,v)*r102CircleFolded β (m.freq i) v ∂haarAddCircle := by
    apply r102_ring_row_constant_of_actual_interval_orthogonality hb (m.str_pos i)
      (m.freq_pos i) H hY hsym
    intro b hb'
    exact r102_interval_original_finite_trace_to_contact_pairing_zero hg hb le_rfl hb'.1 hb'.2
      (m.same_mark i ▸ hGen) (m.same_mark i ▸ hOpt) (m.actual_trace i b hb')
  have real := r102_original_ring_stationary_of_dense_rows hb H hsym m.positive_dense rows
  refine ⟨real, H.comp ⟨fun x=>(0,x),continuous_const.prodMk continuous_id⟩,?_⟩
  exact hY.mono (fun v hv=>(real _ _).symm.trans hv)

#print axioms SK.r102_original_ring_stationary_of_dense_rows
#print axioms SK.r102_original_genuine_marked_optimizer_stationary_of_interval_trace
end SK

