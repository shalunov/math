module

public import SKArticleLeftStrongGeometry
public import SKArticleLeftStrongScalar
public import SKArticleLeftStrongPrice

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory Marked SKCold.Winding
open scoped ENNReal NNReal RealInnerProductSpace
namespace SK
open ScalarCascade

def originalStrongDiag (j : ℕ) (x : CloneRetained) : Kern := x.1 (j,j)

theorem original_strongDiag_cont (j : ℕ) : Continuous (originalStrongDiag j) :=
  (continuous_apply (j,j)).comp continuous_fst

/-- The cap is only asked on genuinely sampled attachments and their
admissible minimizing scalar laws; no radius at a general support point. -/
def OriginalLeftSampledCap {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (N : ℕ→ℕ) (ρ : ProbabilityMeasure CloneRetained) (j : ℕ) : Prop :=
  ∀ᵐ x ∂ρ.toMeasure, ∀ w,physicalAt hg hb N ρ x j w →
    ∀ (α : Measure ↥Band) (_ : IsProbabilityMeasure α) (z : ↥Band),
      AdmissibleTop hb (originalStrongDiag j x) α z →
      continuumPrice Γ β (shiftedMark (β^2/4) 0 (originalStrongDiag j x)) α =
        physicalF Γ β (shiftedMark (β^2/4) 0 (originalStrongDiag j x)) →
      z.val≤cloneActualDualRadius hb x j

/-- Actual strong support of the diagonal marginal of an original
n-first retained ensemble, with the folded law of that diagonal. -/
def OriginalArticleStrongPhase (Γ β : ℝ) (law : SpectrumP) : Prop :=
  ∃ (hg : 0≤Γ) (hb : 0<β) (N : ℕ→ℕ) (i : ∀ k,Fin (N k))
      (ρ : ProbabilityMeasure CloneRetained) (j : ℕ) (D : Kern),
    retainedAlong hg hb N i ρ ∧ D∈(ρ.toMeasure.map (originalStrongDiag j)).support ∧
    FoldedLaw β (cloneCanonicalLag Γ hb D) (law : Measure ℝ)

private theorem corrected_continuous_at_source {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) :
    Continuous (physicalF Γ β) := by
  have l (A B : Kern) : dist (physicalF Γ β A) (physicalF Γ β B)≤(1:ℝ)*dist A B := by
    rw [Real.dist_eq,one_mul,dist_eq_norm,abs_le]
    have a := corrected_lip hg hb (physicalF_exact hg hb) A B
    have b := corrected_lip hg hb (physicalF_exact hg hb) B A
    rw [norm_sub_rev] at b
    exact ⟨by linarith only [b],by linarith only [a]⟩
  exact (LipschitzWith.of_dist_le_mul (K:=(1:ℝ≥0)) (fun A B=>by simpa only [NNReal.coe_one] using l A B)).continuous

/-- The exact §left strong-support closure. Weakly extract the scalar law and
a limit q* of the old tops, realize the limiting law's actual support top q,
and then transfer reflection down from q* to q at the same physical mark.
No assumption of equality of tops, no unsampled directing vector, and no
separate compactness or convergence hypothesis. -/
theorem original_left_contact_at_strong_support
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {N : ℕ→ℕ} {i : ∀ k,Fin (N k)}
    {ρ : ProbabilityMeasure CloneRetained} (orig : retainedAlong hg hb N i ρ)
    {j : ℕ} (cap : OriginalLeftSampledCap hg hb N ρ j)
    {D : Kern} (inSupport : D∈(ρ.toMeasure.map (originalStrongDiag j)).support) :
    ∃ w,retainedMark Γ hb D w ∧
      ∃ (a : ProbabilityMeasure (↥Band)) (z : ↥Band),
        AdmissibleTop hb D a.toMeasure z ∧
        continuumPrice Γ β (shiftedMark (β^2/4) 0 D) a.toMeasure =
          physicalF Γ β (shiftedMark (β^2/4) 0 D) ∧
        HankelPositive β (fun t=>profile Γ hb w t-z.val) := by
  have sample : ∀ᵐ x ∂ρ.toMeasure, ∃ (w : GridSpace β) (a : ProbabilityMeasure (↥Band))
      (q : ↥Band), retainedMark Γ hb (originalStrongDiag j x) w ∧
      AdmissibleTop hb (originalStrongDiag j x) a.toMeasure q ∧
      continuumPrice Γ β (shiftedMark (β^2/4) 0 (originalStrongDiag j x)) a.toMeasure =
        physicalF Γ β (shiftedMark (β^2/4) 0 (originalStrongDiag j x)) ∧
      HankelPositive β (fun t=>profile Γ hb w t-q.val) := by
    filter_upwards [sampled_physical orig,cap] with x h hs
    obtain ⟨w,ret⟩ := (h.1.2.2.2.2 j).1
    have hAt := attached_at orig h ret
    obtain ⟨a,ha,q,top,price⟩ := original_attached_admissible_contact hAt
    have hr0 := hAt.2.2.2.2.1
    have hr : HankelPositive β (fun t=>profile Γ hb w t-cloneActualDualRadius hb x j) := by
      intro m u b hu
      have e (a b : Fin m) : profile Γ hb w (u a+u b)=
          cloneCanonicalLag Γ hb (x.1 (j,j)) (u a+u b) := by
        have hI : u a+u b∈Icc 0 β :=
          ⟨add_nonneg (hu a).1 (hu b).1,by linarith only [(hu a).2,(hu b).2]⟩
        exact (ret.2.2.2.2 hI).symm
      simpa only [hankel,e] using hr0 m u b hu
    have hqs := hs w hAt a ha q top price
    exact ⟨w,⟨a,ha⟩,q,ret,top,price,hr.lower_static hqs⟩
  obtain ⟨x,xg,xlim⟩ := original_strong_support_approximants
    (original_strongDiag_cont j).measurable sample inSupport
  choose w a q ret ad price ref using xg
  let Q := fun n=>(w n,a n,q n)
  obtain ⟨p,_,φ,hφ,pconv⟩ :=
    (isCompact_univ (X:=GridSpace β×(ProbabilityMeasure (↥Band)×↥Band))).isSeqCompact
      (fun n : ℕ=>mem_univ (Q n))
  have wlim : Tendsto (fun n=>w (φ n)) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp pconv
  have alim : Tendsto (fun n=>a (φ n)) atTop (𝓝 p.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto p).comp pconv
  have qlim : Tendsto (fun n=>q (φ n)) atTop (𝓝 p.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto p).comp pconv
  let B := fun n=>originalStrongDiag j (x (φ n))
  have Blim : Tendsto B atTop (𝓝 D) := xlim.comp hφ.tendsto_atTop
  have gd (n : ℕ) := (ret (φ n)).1
  have Good := gridGood_of_tendsto_retained wlim gd
  have dyad := original_dyad_of_strong_retained hg hb wlim Blim gd (fun n=>(ret (φ n)).2.2.2.1)
  obtain ⟨z,zin,zmax,hle⟩ := original_left_compact_top_support alim qlim (fun n=>(ad (φ n)).2.1)
  have sLim := (continuous_subtype_val.tendsto p.2.2).comp qlim
  have rr := original_hankel_sub_of_retained_limits hg hb wlim gd sLim (fun n=>ref (φ n))
  have hr := rr.lower_static hle
  have hPos := positiveClock_tendsto_retained (Blim.sub (sLim.smul_const (probeMark hb 0)))
    (fun n=>(ad (φ n)).2.2)
  have here : AdmissibleTop hb D p.2.1.toMeasure z :=
    ⟨zin,zmax,positiveClock_lower_original_static hb hle hPos⟩
  let X := fun Z : Kern=>shiftedMark (β^2/4) 0 Z
  have xCont : Continuous X := by unfold X shiftedMark; fun_prop
  have hMarks := (xCont.tendsto D).comp Blim
  have pCont := corrected_continuous_at_source hg hb
  have ct := tendsto_nhds_unique
    ((original_left_continuum_price_tendsto hg hb hMarks alim).congr (fun n=>price (φ n)))
    ((pCont.tendsto (X D)).comp hMarks)
  have tOpt : D∈optimizerSet β (physicalF Γ β) 0 := by
    let c := fun Z : Kern=>contactValue β (physicalF Γ β) 0 Z
    have hh : Continuous c := by
      change Continuous (fun Z=>physicalF Γ β (shiftedMark (β^2/4) 0 Z)-β^2/4*‖Z‖^2)
      exact (pCont.comp xCont).sub (continuous_const.mul (continuous_norm.pow 2))
    exact tendsto_nhds_unique (((hh.tendsto D).comp Blim).congr
      (fun n=>(ret (φ n)).2.2.1)) tendsto_const_nhds
  have P0 : profile Γ hb p.1 0=1 := by
    simpa only [origin] using (profile_tick hg Good (origin hb)).trans (Good.diag _)
  have hqv := (zmax z zin).1
  have fullRef : HankelPositive β (profile Γ hb p.1) := by
    simpa only [sub_zero] using hr.lower_static hqv
  obtain ⟨law,lf,lu⟩ := microscopic_folding hb (profile_cont hg hb p.1).continuousOn P0
    (fun t ht=>profile_symm hg Good ht) fullRef
  have out : retainedMark Γ hb D p.1 :=
    ⟨Good,⟨law,lf,lu⟩,tOpt,dyad,clone_canonical_lag_KMS hg hb dyad lf⟩
  exact ⟨p.1,out,p.2.1,z,here,ct,hr⟩

end SK

namespace SKCold.ArticleLeft
open SK SK.ScalarCascade

/-- The already-verified physical packet now requires only reflection of the
actual top-subtracted profile at this mark. It does not require a sampled
radius or physicalAt at the limit. -/
theorem original_article_left_packets_of_reflected_contact
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 0<Γ) (hb : 0<β) {D : Kern} {w : GridSpace β}
    (ret : retainedMark Γ hb D w)
    {law : SpectrumP} (hLaw : FoldedLaw β (cloneCanonicalLag Γ hb D) (law : Measure ℝ))
    {a : ProbabilityMeasure (↥Band)} {z : ↥Band}
    (top : AdmissibleTop hb D a.toMeasure z)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) 0 D) a.toMeasure =
      physicalF Γ β (shiftedMark (β^2/4) 0 D))
    (hh : HankelPositive β (fun t=>profile Γ hb w t-z.val)) :
    ∃ r : Residual μ prior hg hb,r.top=z.val ∧ Nonempty (FoldedSplit r.top law) := by
  obtain ⟨H,hC,pH,eH,bH,hP,hD⟩ := original_retained_periodic_closed_profile hg.le hb ret
  have hf : FoldedLaw β H (law : Measure ℝ) :=
    ⟨hLaw.prob,hLaw.support,fun t ht=>(hP ht).trans
      ((ret.2.2.2.2 ht).symm.trans (hLaw.value t ht))⟩
  have ref : HankelPositive β (fun t=>H t-z.val) := by
    intro n u b hu
    have e (i j : Fin n) : H (u i+u j)=profile Γ hb w (u i+u j) := by
      have h : u i+u j∈Icc 0 β :=
        ⟨add_nonneg (hu i).1 (hu j).1,by linarith only [(hu i).2,(hu j).2]⟩
      exact hP h
    simpa only [hankel,e] using hh n u b hu
  have hq := (top.2.1 z top.1).1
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
    exact e ▸ ref.pointwise_on_circle kI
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
    hC.continuousOn pH hf ret hP hD top price le_rfl ref K rN rC pR eR (fun t _=>hSame t)
  exact ⟨r,eqr,fold⟩

/-- At the actual source strong-support phase, the only open model input is
the sampled same-array cap on the corresponding retained ensembles. -/
theorem original_article_left_packets_of_strong_phase
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 0<Γ) (hb : 0<β) {law : SpectrumP}
    (actual : OriginalArticleStrongPhase Γ β law)
    (cap : ∀ {N : ℕ→ℕ} {i : ∀ k,Fin (N k)} {ρ : ProbabilityMeasure CloneRetained},
      retainedAlong hg.le hb N i ρ → ∀ j,OriginalLeftSampledCap hg.le hb N ρ j) :
    ∃ r : Residual μ prior hg hb, Nonempty (FoldedSplit r.top law) := by
  obtain ⟨_,_,N,i,ρ,j,D,orig,support,hLaw⟩ := actual
  obtain ⟨w,ret,a,z,top,price,ref⟩ :=
    original_left_contact_at_strong_support hg.le hb orig (cap orig j) support
  obtain ⟨r,_,f⟩ := original_article_left_packets_of_reflected_contact prior hg hb
    ret hLaw top price ref
  exact ⟨r,f⟩

/-- Exact cofinal left interface, now for every strong-support phase of any
original retained ensemble, not an almost-everywhere restricted subfamily. -/
theorem original_article_left_realization_of_sampled_caps
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    (sampled : ∃ ε>0,∀ Γ : ℝ,∀ hg : 1<Γ,PhysicalCapThreshold μ-ε<Γ →
      Γ<PhysicalCapThreshold μ → ∀ (β : ℝ) (hb : 0<β)
      {N : ℕ→ℕ} {i : ∀ k,Fin (N k)} {ρ : ProbabilityMeasure CloneRetained},
      retainedAlong (zero_lt_one.trans hg).le hb N i ρ →
      ∀ j,OriginalLeftSampledCap (zero_lt_one.trans hg).le hb N ρ j) :
    ArticleLeftRealization μ prior OriginalArticleStrongPhase := by
  obtain ⟨ε,hε,S⟩ := sampled
  refine ⟨ε,hε,?_⟩
  intro Γ hg hNear hLeft β hβ hCold ν hOrig
  have hg' : 0<Γ := zero_lt_one.trans hg
  have r (n : ℕ) : ∃ r : Residual (μ Γ) (prior Γ hg') hg' (hβ n),
      Nonempty (FoldedSplit r.top (ν n)) :=
    original_article_left_packets_of_strong_phase (prior Γ hg') hg' (hβ n) (hOrig n)
      (fun h j=>S Γ hg hNear hLeft (β n) (hβ n) h j)
  choose fitted fold using r
  exact ⟨fitted,fold⟩

end SKCold.ArticleLeft

#print axioms SK.original_strongDiag_cont
#print axioms SK.original_left_contact_at_strong_support
#print axioms SKCold.ArticleLeft.original_article_left_packets_of_reflected_contact
#print axioms SKCold.ArticleLeft.original_article_left_packets_of_strong_phase
#print axioms SKCold.ArticleLeft.original_article_left_realization_of_sampled_caps

