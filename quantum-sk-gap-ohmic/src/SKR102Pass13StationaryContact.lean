module
public import SKR102Pass13SameBase
public import SKCloneRetainedPin
public import SKOriginalScalarTerminal
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SK
open SKPressureContact ScalarCascade

/-- Expose the actual stationary lag of the retained Pass13 diagonal on
the whole real line. Its value on the centered unit-clock square is
not a new covariance: it is the very attached D. -/
theorem original_retained_periodic_dyad {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {D : Kern} {w : GridSpace β} (h : retainedMark Γ hb D w) :
    ∃ c : ℝ→ℝ, Tame c ∧ Function.Periodic c β ∧ Function.Even c ∧ (∀ t,0≤c t) ∧
      r102CircleDyad β c =ᵐ[clock2] D := by
  let P := profile Γ hb w
  let F : ℝ→ℝ := fun t=>β*Int.fract (t/β)
  let c := P ∘ F
  have hF (t : ℝ) : F t∈Icc 0 β := by
    unfold F
    exact ⟨mul_nonneg hb.le (Int.fract_nonneg _),
      mul_le_of_le_one_right hb.le (Int.fract_lt_one _).le⟩
  have hc : Tame c := by
    refine ⟨(profile_cont hg hb w).measurable.comp (measurable_const.mul
      (measurable_fract.comp (measurable_id.div_const β))),1,fun t=>?_⟩
    have b := profile_bound hg h.1 (hF t)
    exact abs_le.mpr b
  have hp : Function.Periodic c β := by
    intro t
    change P (β*Int.fract ((t+β)/β))=P (β*Int.fract (t/β))
    rw [add_div,div_self hb.ne',show (1:ℝ)=((1:ℤ):ℝ) by norm_num,Int.fract_add_intCast]
  have he : Function.Even c := by
    intro t
    change P (β*Int.fract (-t/β))=P (β*Int.fract (t/β))
    rw [neg_div]
    by_cases z : Int.fract (t/β)=0
    · rw [z,Int.fract_neg_eq_zero.mpr z]
    rw [Int.fract_neg z,show β*(1-Int.fract (t/β))=β-F t by unfold F; ring]
    exact profile_symm hg h.1 (hF t)
  obtain ⟨ν,hν⟩ := h.2.1.exists
  have hn (t : ℝ) : 0≤c t := by
    change 0≤profile Γ hb w (F t)
    rw [hν.value _ (hF t)]
    exact integral_nonneg (fun x=>by unfold thermal; positivity)
  have same (t : ℝ) (ht : t∈Ico 0 β) : c t=P t := by
    change P (β*Int.fract (t/β))=P t
    rw [Int.fract_eq_self.mpr ⟨div_nonneg ht.1 hb.le,(div_lt_one hb).mpr ht.2⟩,
      show β*(t/β)=t by field_simp]
  have sq : ∀ᵐ u ∂clock2, u.1∈Ioc (0:ℝ) 1 ∧ u.2∈Ioc (0:ℝ) 1 := by
    have a : ∀ᵐ y ∂clock, y∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    exact (Measure.quasiMeasurePreserving_fst.ae a).and (Measure.quasiMeasurePreserving_snd.ae a)
  refine ⟨c,hc,hp,he,hn,?_⟩
  filter_upwards [sq,h.2.2.2.1] with u hu hD
  have hab : |β*u.1-β*u.2|<β := by
    apply abs_lt.mpr
    constructor <;> nlinarith only [mul_pos hb hu.1.1,mul_pos hb hu.2.1,
      mul_le_mul_of_nonneg_left hu.1.2 hb.le,mul_le_mul_of_nonneg_left hu.2.2 hb.le]
  have eabs (t : ℝ) : c t=c |t| := by
    by_cases hneg : t≤0
    · rw [abs_of_nonpos hneg,he]
    · rw [abs_of_nonneg (le_of_not_ge hneg)]
  rw [r102CircleDyad,mul_sub,eabs,same _ ⟨abs_nonneg _,hab⟩]
  exact hD

/-- An actual unmarked Gibbs optimizer with Wick equality has integrated
ordinary susceptibility at most one, if represented by its actual
stationary lag. This is the genuine scalar zero-field stability probe,
not the assumed strict mass of an independently chosen trial ring. -/
theorem original_contact_stationary_mass_le_one {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {D : Kern} {c : ℝ→ℝ} (hc : Tame c) (hp : Function.Periodic c β)
    (hRep : r102CircleDyad β c =ᵐ[clock2] D)
    (hOpt : D∈optimizerSet β (physicalF Γ β) 0)
    (hTouch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D)) :
    (∫ t in (0:ℝ)..β,c t)≤1 := by
  let X := ringField β 1 D
  have fixed := ring_at_contact hg hb (K:=0) hOpt
    (by simpa only [original_zero_shifted_mark] using hTouch)
  rw [original_zero_shifted_mark] at fixed
  have he := fixed (probeMark hb 0)
  have hH (p : History 1) :
      localMark β (probeMark hb 0) p=(timeMean β (0:Fin 1) p)^2 := by
    rw [localMark,Nat.cast_one,one_mul]
    exact at_one_site_static_probe hb p
  rw [show localMark (n:=1) β (probeMark hb 0) =
    (fun p : History 1=>(timeMean β (0:Fin 1) p)^2) from funext hH] at he
  have hi : inner ℝ (probeMark hb 0) D=∫ y,r102CircleDyad β c y ∂clock2 := by
    rw [real_inner_comm,probe_pair]
    unfold oscProbe oscillator
    simp only [abs_zero,thermal_zero,one_mul]
    exact integral_congr_ae hRep.symm
  have iC : Integrable (r102CircleDyad β c) clock2 := by
    obtain ⟨R,hR⟩ := hc.2
    refine Integrable.of_bound (r102_circle_dyad_meas hc.1).aestronglyMeasurable R ?_
    exact Eventually.of_forall fun y=>by rw [Real.norm_eq_abs];exact hR _
  have hm : β*(∫ y,r102CircleDyad β c y ∂clock2)=∫ t in (0:ℝ)..β,c t := by
    rw [integral_prod_symm _ iC,←integral_const_mul]
    simp_rw [r102_circle_col_mass hb hp]
    simp
  have hcap := necessary_stability hg hb X (le_antisymm (contact_ring_upper hg hb X) hTouch)
  rw [he,hi,hm] at hcap
  exact hcap

/-- A genuine attached unmarked zero-top minimizer gives a nonnegative
periodic stationary fixed point on the actual original Marked ring,
with the scalar stability mass bound. No identification with a
different diagonal is assumed. -/
theorem pass13_attached_zero_top_stationary_ring
    {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β} {N : ℕ→ℕ}
    {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained} {j : ℕ}
    {w : GridSpace β} (hAt : physicalAt hg hb N ρ x j w)
    (hZero : ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ z : ↥Band,
      AdmissibleTop hb (x.1 (j,j)) α z ∧ z.val=0 ∧
        continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α=
          physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j)))) :
    let D := x.1 (j,j)
    D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) ∧
      ∃ c : ℝ→ℝ, Tame c ∧ Function.Periodic c β ∧ Function.Even c ∧ (∀ t,0≤c t) ∧
        r102CircleDyad β c =ᵐ[clock2] D ∧
        r102RingCov Γ β (ringField β 1 D) =ᵐ[clock2] D ∧
        (∫ t in (0:ℝ)..β,c t)≤1 := by
  obtain ⟨hOpt,hTouch⟩ := (pass13_actual_base_contact_iff_one_zero_top hAt).mpr hZero
  obtain ⟨c,hc,hp,he,hn,hRep⟩ := original_retained_periodic_dyad hg hb hAt.2.1
  refine ⟨hOpt,hTouch,c,hc,hp,he,hn,hRep,?_,?_⟩
  · have h := ring_at_contact hg hb (K:=0) hOpt
      (by simpa only [original_zero_shifted_mark] using hTouch)
    rw [original_zero_shifted_mark] at h
    let D := x.1 (j,j)
    let Y := r102CanonicalRingMap Γ β 1 hg hb D
    have a : Y =ᵐ[clock2] r102RingCov Γ β (ringField β 1 D) :=
      r102_canonical_map_ae hg hb 1 D
    have hY := actual_ringFixed_of_covariance_ae hg hb _ _ a
    have eq : Y=D := ext_inner_left ℝ (fun v=>(hY v).symm.trans (h v))
    exact a.symm.trans (Eventually.of_forall fun y=>congrArg (fun Z : Kern=>Z y) eq)
  · exact original_contact_stationary_mass_le_one hg hb hc hp hRep hOpt hTouch

end SK
end
end

#print axioms SK.original_retained_periodic_dyad
#print axioms SK.original_contact_stationary_mass_le_one
#print axioms SK.pass13_attached_zero_top_stationary_ring
