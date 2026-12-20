module

public import SKArticleLeftRetainedTerminal
public import SKOriginalStandaloneArticle
public import SKRJoint
public import SKRandomFold
public import SKReflectedCloneRadius
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology Marked SKCold.Winding
open scoped ENNReal
namespace SK
open ScalarCascade

/-- On a realized retained diagonal, the whole-line periodic
representative is exactly its own closed-circle profile, including the seam.
No covariance or closed-endpoint identification is an input. -/
theorem original_retained_periodic_closed_profile {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {D : Kern} {w : GridSpace β} (ret : retainedMark Γ hb D w) :
    ∃ H : ℝ→ℝ, Continuous H ∧ Function.Periodic H β ∧ Function.Even H ∧
      (∀ t, |H t|≤1) ∧ EqOn H (profile Γ hb w) (Icc 0 β) ∧
      r102CircleDyad β H =ᵐ[clock2] D := by
  let P := profile Γ hb w
  let F : ℝ→ℝ := fun t=>β*Int.fract (t/β)
  let H := P ∘ F
  have hF (t : ℝ) : F t∈Icc 0 β :=
    ⟨mul_nonneg hb.le (Int.fract_nonneg _),
      mul_le_of_le_one_right hb.le (Int.fract_lt_one _).le⟩
  have e01 : P 0=P β := by
    have h := profile_symm hg ret.1 (show (0:ℝ)∈Icc 0 β from ⟨le_rfl,hb.le⟩)
    simpa only [P,sub_zero] using h.symm
  have hC : Continuous H := by
    have hV : Continuous (fun u : ℝ=>P (β*u)) :=
      (profile_cont hg hb w).comp (continuous_const.mul continuous_id)
    have hp : (fun u : ℝ=>P (β*u)) 0=(fun u : ℝ=>P (β*u)) 1 := by
      simpa only [mul_zero,mul_one] using e01
    exact (hV.continuousOn.comp_fract'' hp).comp (continuous_id.div_const β)
  have hP : Function.Periodic H β := by
    intro t
    change P (β*Int.fract ((t+β)/β))=P (β*Int.fract (t/β))
    rw [add_div,div_self hb.ne',show (1:ℝ)=((1:ℤ):ℝ) by norm_num,Int.fract_add_intCast]
  have hE : Function.Even H := by
    intro t
    change P (β*Int.fract (-t/β))=P (β*Int.fract (t/β))
    rw [neg_div]
    by_cases z : Int.fract (t/β)=0
    · rw [z,Int.fract_neg_eq_zero.mpr z]
    rw [Int.fract_neg z,show β*(1-Int.fract (t/β))=β-F t by unfold F; ring]
    exact profile_symm hg ret.1 (hF t)
  have hB (t : ℝ) : |H t|≤1 := abs_le.mpr (profile_bound hg ret.1 (hF t))
  have eq : EqOn H P (Icc 0 β) := by
    intro t ht
    rcases ht.2.eq_or_lt with endp|inP
    · rw [endp,←e01]
      change P (β*Int.fract (β/β))=P 0
      simp [hb.ne']
    · change P (β*Int.fract (t/β))=P t
      rw [Int.fract_eq_self.mpr ⟨div_nonneg ht.1 hb.le,(div_lt_one hb).mpr inP⟩,
        mul_div_cancel₀ _ hb.ne']
  have sq : ∀ᵐ u ∂clock2, u.1∈Ioc (0:ℝ) 1 ∧ u.2∈Ioc (0:ℝ) 1 := by
    have a : ∀ᵐ y ∂clock, y∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    exact (Measure.quasiMeasurePreserving_fst.ae a).and (Measure.quasiMeasurePreserving_snd.ae a)
  refine ⟨H,hC,hP,hE,hB,eq,?_⟩
  filter_upwards [sq,ret.2.2.2.1] with u hu hD
  have hab : |β*u.1-β*u.2|≤β := by
    apply abs_le.mpr
    constructor <;> nlinarith only [mul_pos hb hu.1.1,mul_pos hb hu.2.1,
      mul_le_mul_of_nonneg_left hu.1.2 hb.le,mul_le_mul_of_nonneg_left hu.2.2 hb.le]
  have eabs (t : ℝ) : H t=H |t| := by
    by_cases hneg : t≤0
    · rw [abs_of_nonpos hneg,hE]
    · rw [abs_of_nonneg (le_of_not_ge hneg)]
  rw [r102CircleDyad,mul_sub,eabs,eq ⟨abs_nonneg _,hab⟩]
  exact hD

/-- The original sampled phase's selected spectral probability is not
a choice of disorder barycenter. The exact same grid phase appears
in the attachment and in its own folded law. -/
theorem original_grid_folded_attachment_ae {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {ν : ProbabilityMeasure (GridSpace β)} (lim : GridLimit hg hb ν) :
    ∃ (N : ℕ→ℕ) (ρ : ProbabilityMeasure CloneRetained) (f : GridSpace β→SpectrumP),
      Measurable (fun w=>(f w : Measure ℝ)) ∧
        ∀ᵐ w ∂ν.toMeasure, ∃ x,
          physicalAt hg hb N ρ x 0 w ∧ FoldedLaw β (profile Γ hb w) (f w : Measure ℝ) := by
  obtain ⟨N,_,ρ,_,_,_,_,attach⟩ := physical_attachment lim
  obtain ⟨f,hf,fold⟩ := measurable_random_law lim
  refine ⟨N,ρ,f,hf,?_⟩
  filter_upwards [attach,fold] with w hw hf'
  obtain ⟨x,hx⟩ := hw
  exact ⟨x,hx,hf'⟩

/-- Precisely the same-phase attachment input not obtained from an
abstract strong-support or weak accumulation assertion. The scalar
top is required to be dominated by the radius of this same array. -/
def OriginalArticleAttachedScalarPhaseAt (Γ β : ℝ) (law : SpectrumP) : Prop :=
  ∃ (hg : 0≤Γ) (hb : 0<β) (N : ℕ→ℕ) (ρ : ProbabilityMeasure CloneRetained)
    (x : CloneRetained) (j : ℕ) (w : GridSpace β),
    physicalAt hg hb N ρ x j w ∧ FoldedLaw β (profile Γ hb w) (law : Measure ℝ) ∧
    ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ (z : ↥Band),
      AdmissibleTop hb (x.1 (j,j)) α z ∧
      continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α =
        physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) ∧
      z.val≤cloneActualDualRadius hb x j


/-- A realized original attachment already gives an admissible minimizing
contact: the actual perturbation selection at a single exponent is enough.
Only comparison of its scalar top with the same-array radius remains. -/
theorem original_attached_admissible_contact
    {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β}
    {N : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}
    {j : ℕ} {w : GridSpace β} (a : physicalAt hg hb N ρ x j w) :
    ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ (z : ↥Band),
      AdmissibleTop hb (x.1 (j,j)) α z ∧
      continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α =
        physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) := by
  obtain ⟨_,_,π,z,_,_,_,top,price,_,_⟩ :=
    a.2.2.2.2.2.2.1 (1/3) (by norm_num : (1/3:ℝ)∈Ioo (1/4) (1/2))
  exact ⟨overlapMarginal π,inferInstance,z,top,price⟩

/-- The printed sampled cap supplies the weaker chosen-contact premises.
No minimizer is postulated, and the cap is tested only on the exact
admissible minimizing laws at this genuine physical mark. -/
theorem original_attached_scalar_phase_of_same_array_cap
    {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β}
    {N : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}
    {j : ℕ} {w : GridSpace β} (a : physicalAt hg hb N ρ x j w)
    {law : SpectrumP} (fold : FoldedLaw β (profile Γ hb w) (law : Measure ℝ))
    (cap : ∀ (α : Measure ↥Band) (_ : IsProbabilityMeasure α) (z : ↥Band),
      AdmissibleTop hb (x.1 (j,j)) α z →
      continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α =
        physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) →
      z.val≤cloneActualDualRadius hb x j) :
    OriginalArticleAttachedScalarPhaseAt Γ β law := by
  obtain ⟨α,hα,z,top,price⟩ := original_attached_admissible_contact a
  exact ⟨hg,hb,N,ρ,x,j,w,a,fold,α,hα,z,top,price,cap α hα z top price⟩


end SK

namespace SKCold.ArticleLeft
open SK SK.ScalarCascade

/-- The actual attached phase supplies both original §left witnesses.
The derived bath is exactly H−q everywhere; H is the periodic extension
of that very grid profile. Folded-law match is same-phase, not merely existence
of some frequency probability. -/
theorem original_article_left_packets_of_physicalAt
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 0<Γ) (hb : 0<β)
    {N : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained}
    {j : ℕ} {w : GridSpace β} (a : physicalAt hg.le hb N ρ x j w)
    {law : SpectrumP} (hLaw : FoldedLaw β (profile Γ hb w) (law : Measure ℝ))
    {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
    (top : AdmissibleTop hb (x.1 (j,j)) α z)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α =
      physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))))
    (leR : z.val≤cloneActualDualRadius hb x j) :
    ∃ r : Residual μ prior hg hb, r.top=z.val ∧
      Nonempty (FoldedSplit r.top law) := by
  let D := x.1 (j,j)
  let s := cloneActualDualRadius hb x j
  have ret : retainedMark Γ hb D w := a.2.1
  obtain ⟨H,hC,pH,eH,bH,hP,hD⟩ := original_retained_periodic_closed_profile hg.le hb ret
  have hf : FoldedLaw β H (law : Measure ℝ) :=
    ⟨hLaw.prob,hLaw.support,fun t ht=>(hP ht).trans (hLaw.value t ht)⟩
  have ref0 : HankelPositive β (fun t=>cloneCanonicalLag Γ hb D t-s) := a.2.2.2.2.1
  have ref : HankelPositive β (fun t=>H t-s) := by
    intro n u b hu
    have e (i j : Fin n) : H (u i+u j)=cloneCanonicalLag Γ hb D (u i+u j) := by
      have h : u i+u j∈Icc 0 β :=
        ⟨add_nonneg (hu i).1 (hu j).1,by linarith only [(hu i).2,(hu j).2]⟩
      exact (hP h).trans (ret.2.2.2.2 h).symm
    have p := ref0 n u b hu
    simp only [hankel,e] at p ⊢
    exact p
  have pQ := (actual_residual_without_minimum_assumption hb.le leR ref).2.1
  obtain ⟨η,fw⟩ := construct_forward hg.le hb (shiftedMark (β^2/4) 0 D) α
  have hq : 0≤z.val := by
    rw [minimizing_top hg.le hb price top fw]
    exact integral_nonneg (fun _=>sq_nonneg _)
  let R : ℝ→ℝ := fun t=>H t-z.val
  have pR : Function.Periodic R β := fun t=>by simp only [R,pH t]
  have rC : Continuous R := hC.sub continuous_const
  have rN (t : ℝ) : 0≤R t := by
    let k : ℤ := ⌊t/β⌋
    have kf : t-(k:ℝ)*β=β*Int.fract (t/β) := by
      rw [Int.fract]
      dsimp only [k]
      rw [mul_sub,mul_div_cancel₀ _ hb.ne']
      ring
    have kI : t-(k:ℝ)*β∈Icc 0 β := by
      rw [kf]
      exact ⟨mul_nonneg hb.le (Int.fract_nonneg _),
        mul_le_of_le_one_right hb.le (Int.fract_lt_one _).le⟩
    have e : R (t-(k:ℝ)*β)=R t := pR.sub_int_mul_eq k
    exact e ▸ pQ _ kI
  let K : ColdIterBath := ⟨R,rC.measurable,fun t=>by
    rw [abs_of_nonneg (rN t)]
    exact (sub_le_self _ hq).trans (le_abs_self (H t) |>.trans (bH t))⟩
  have eR : Function.Even R := fun t=>by simp only [R,eH t]
  have hSame (t : ℝ) : K.val t+z.val=H (β*sourceClockPin β t) := by
    change H t-z.val+z.val=_
    rw [sub_add_cancel]
    by_cases h : t<0
    · rw [sourceClockPin,if_pos h,show β*(1+t/β)=t+β by field_simp; ring,pH]
    · rw [sourceClockPin,if_neg h,mul_div_cancel₀ _ hb.ne']
  obtain ⟨r,eqr,_,fold⟩ := closed_original_left_witnesses_of_retained_contact prior hg hb
    hC.continuousOn pH hf ret hP hD top price leR ref K rN rC pR eR (fun t _=>hSame t)
  exact ⟨r,eqr,fold⟩

/-- With a concrete same-phase attachment, no new spectral law, raw
stationarity, or residual-cap premise remains. -/
theorem original_article_left_packets_of_attached_phase
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 0<Γ) (hb : 0<β) {law : SpectrumP}
    (attached : OriginalArticleAttachedScalarPhaseAt Γ β law) :
    ∃ r : Residual μ prior hg hb,Nonempty (FoldedSplit r.top law) := by
  obtain ⟨_,_,N,ρ,x,j,w,a,fold,α,hProb,z,admit,price,leR⟩ := attached
  let _ : IsProbabilityMeasure α := hProb
  obtain ⟨r,_,support⟩ := original_article_left_packets_of_physicalAt prior hg hb a fold admit price leR
  exact ⟨r,support⟩

/-- Establish the exact article interface for a cofinal family in the
fixed-field left neighborhood. The sole hypothesis is that every requested
original phase in that family has the literal attached law and one
admissible minimizing contact with its true same-array radius. -/
theorem original_article_left_realization_of_attached_phases
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    {originalPhase : ℝ→ℝ→SpectrumP→Prop}
    (attach : ∃ ε>0, ∀ Γ : ℝ,1<Γ → PhysicalCapThreshold μ-ε<Γ →
      Γ<PhysicalCapThreshold μ → ∀ β : ℕ→ℝ,(∀ n,0<β n) → Tendsto β atTop atTop →
      ∀ ν : ℕ→SpectrumP,(∀ n,originalPhase Γ (β n) (ν n)) →
        ∀ n,OriginalArticleAttachedScalarPhaseAt Γ (β n) (ν n)) :
    ArticleLeftRealization μ prior originalPhase := by
  obtain ⟨ε,hε,hAttach⟩ := attach
  refine ⟨ε,hε,?_⟩
  intro Γ hg hNear hLeft β hβ hCold ν hOrig
  have hΓ : 0<Γ := zero_lt_one.trans hg
  have packets (n : ℕ) : ∃ r : Residual (μ Γ) (prior Γ hΓ) hΓ (hβ n),
      Nonempty (FoldedSplit r.top (ν n)) :=
    original_article_left_packets_of_attached_phase (prior Γ hΓ) hΓ (hβ n)
      (hAttach Γ hg hNear hLeft β hβ hCold ν hOrig n)
  choose r fold using packets
  exact ⟨r,fold⟩

end SKCold.ArticleLeft

#print axioms SK.original_retained_periodic_closed_profile
#print axioms SK.original_grid_folded_attachment_ae
#print axioms SK.original_attached_admissible_contact
#print axioms SK.original_attached_scalar_phase_of_same_array_cap
#print axioms SKCold.ArticleLeft.original_article_left_packets_of_physicalAt
#print axioms SKCold.ArticleLeft.original_article_left_packets_of_attached_phase
#print axioms SKCold.ArticleLeft.original_article_left_realization_of_attached_phases

