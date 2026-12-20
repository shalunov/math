module
public import SKColdPhysicalMinimal
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal
namespace SKCold

def lineMass (K : ColdIterBath) : ℝ := ∫ t,K.val t

/-- The rate-parametric reciprocal current comparison of R102
   (eq:sklt-ordered), written without division and only on the actual
   nonnegative capped inputs to the physical free-line map. -/
def OrderedLineMass (μ : Measure PathP) [IsProbabilityMeasure μ] : Prop :=
  ∀ C K : ColdIterBath, (∀ t,0≤C.val t) → (∀ t,C.val t≤K.val t) →
    Integrable C.val → Integrable K.val → lineMass K≤1 →
    Integrable (physicalFreeLineUpdate μ K).val ∧
    lineMass (physicalFreeLineUpdate μ K)-lineMass (physicalFreeLineUpdate μ C) ≤
      lineMass (physicalFreeLineUpdate μ K)*lineMass (physicalFreeLineUpdate μ C)*
      (lineMass K-lineMass C)

def CappedPhysicalLine (μ : Measure PathP) [IsProbabilityMeasure μ] : Prop :=
  Integrable (physicalLineLeast μ).val ∧ lineMass (physicalLineLeast μ)≤1

theorem lineMass_mono {C K : ColdIterBath}
    (hC : Integrable C.val) (hK : Integrable K.val) (h : ∀ t,C.val t≤K.val t) :
    lineMass C≤lineMass K := integral_mono hC hK h

theorem lineMass_nonneg {C : ColdIterBath} (hC : ∀ t,0≤C.val t) : 0≤lineMass C :=
  integral_nonneg hC

theorem physicalLineLeast_nonneg {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (t : ℝ) :
    0≤(physicalLineLeast μ).val t :=
  depthSupBath_nonneg _ (physicalFreeLineIter_nonneg prior hΓ) t

theorem physicalLineLeast_mass_cap_of_depth {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ b : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hb : 0≤b)
    (h : ∀ n, Integrable (physicalFreeLineIter μ n).val ∧ lineMass (physicalFreeLineIter μ n)≤b) :
    Integrable (physicalLineLeast μ).val ∧ lineMass (physicalLineLeast μ)≤b := by
  let F := physicalFreeLineIter μ
  let C := physicalLineLeast μ
  have hFn (j : ℕ) := physicalFreeLineIter_nonneg prior hΓ j
  have hCn := physicalLineLeast_nonneg prior hΓ
  have hD (t : ℝ) : ENNReal.ofReal (C.val t)=⨆ j,ENNReal.ofReal ((F j).val t) := by
    have hlat := ENNReal.tendsto_ofReal
      (depthSupBath_tendsto F t (physicalFreeLineIter_mono prior hΓ t))
    have hmono : Monotone (fun j => ENNReal.ofReal ((F j).val t)) := fun j k hjk =>
      ENNReal.ofReal_le_ofReal (physicalFreeLineIter_mono prior hΓ t hjk)
    exact tendsto_nhds_unique hlat (tendsto_atTop_iSup hmono)
  have hB : (∫⁻ t,ENNReal.ofReal (C.val t))≤ENNReal.ofReal b := by
    simp_rw [hD]
    rw [lintegral_iSup (fun j => (F j).property.1.ennreal_ofReal)
      (fun j k hkj t => ENNReal.ofReal_le_ofReal (physicalFreeLineIter_mono prior hΓ t hkj))]
    apply iSup_le
    intro j
    rw [← ofReal_integral_eq_lintegral_ofReal (h j).1 (Eventually.of_forall (hFn j))]
    exact ENNReal.ofReal_le_ofReal (h j).2
  have hI : Integrable C.val := ⟨C.property.1.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hCn)).mpr
      (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,(ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hCn)).trans_le hB

/-- Comparison with any actual nonnegative strict supersolution caps
    the literal cofinal zero-start Picard law, which is already fixed. -/
theorem physicalLineLeast_mass_cap_of_super {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {C : ColdIterBath}
    (hn : ∀ t,0≤C.val t) (hI : Integrable C.val)
    (hC : ∀ t,(physicalFreeLineUpdate μ C).val t≤C.val t) :
    Integrable (physicalLineLeast μ).val ∧ lineMass (physicalLineLeast μ)≤lineMass C := by
  have hl := physicalLineLeast_le_super prior hΓ hn hC
  have hL : Integrable (physicalLineLeast μ).val :=
    hI.mono' (physicalLineLeast μ).property.1.aestronglyMeasurable
      (Eventually.of_forall fun t=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (physicalLineLeast_nonneg prior hΓ t)]
        exact hl t)
  exact ⟨hL,lineMass_mono hL hI hl⟩

/-- The source uniqueness proof requires only the ordered row, not a
    contraction at critical mass one. The output equality is pointwise
    for continuous representatives, rather than a.e. equality. -/
theorem physicalLineLeast_unique_capped {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hOrd : OrderedLineMass μ)
    {C : ColdIterBath} (hn : ∀ t,0≤C.val t) (hI : Integrable C.val)
    (hCap : lineMass C≤1) (hC : physicalFreeLineUpdate μ C=C)
    (hCont : Continuous C.val) (hLCont : Continuous (physicalLineLeast μ).val) :
    C=physicalLineLeast μ := by
  let L := physicalLineLeast μ
  have hPoint : ∀ t,L.val t≤C.val t :=
    physicalLineLeast_le_super prior hΓ hn fun t=>by rw [hC]
  have hL : Integrable L.val ∧ lineMass L≤lineMass C :=
    physicalLineLeast_mass_cap_of_super prior hΓ hn hI fun t=>by rw [hC]
  have hLF : physicalFreeLineUpdate μ L=L :=
    Subtype.ext (funext (physicalLineLeast_fixed prior hΓ))
  have hOrd' := (hOrd L C (physicalLineLeast_nonneg prior hΓ) hPoint hL.1 hI hCap).2
  rw [hC,hLF] at hOrd'
  have hm : lineMass L=lineMass C := by
    by_contra! hne
    have hg : 0<lineMass C-lineMass L := sub_pos.mpr (lt_of_le_of_ne hL.2 hne)
    have hprod0 := lineMass_nonneg (physicalLineLeast_nonneg prior hΓ)
    have hprod : lineMass C*lineMass L<1 := by
      calc
        _ ≤ 1*lineMass L := mul_le_mul_of_nonneg_right hCap hprod0
        _ < 1 := by rw [one_mul]; linarith
    exact (not_lt_of_ge hOrd') (by simpa only [one_mul] using mul_lt_mul_of_pos_right hprod hg)
  have hZero : (∫ t, C.val t-L.val t)=0 := by
    change (∫ t,(C.val-L.val) t)=0
    rw [integral_sub' hI hL.1]
    exact sub_eq_zero.mpr hm.symm
  have hAE0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t=>sub_nonneg.mpr (hPoint t)) (hI.sub hL.1)).mp hZero
  have hAE : C.val=ᵐ[volume] L.val := hAE0.mono (fun t h=>sub_eq_zero.mp h)
  exact Subtype.ext ((hCont.ae_eq_iff_eq volume hLCont).mp hAE)

/-- Bound for the monotone stepped proof of saturation. No signed L¹
    Lipschitz bound and no Banach fixed-point argument are required. -/
theorem ordered_small_margin_step {m b v u : ℝ} (hm : 0≤m) (hmb : m<b)
    (hv' : v≤b/(1+b*(b-m)))
    (h : u-v≤u*v*(b-m)) : u≤b := by
  have hs : 0≤b-m := (sub_pos.mpr hmb).le
  have hb0 : 0<b := hm.trans_lt hmb
  have hden : 0<1+b*(b-m) := by positivity
  have hcoeff : 0<1-v*(b-m) := by
    have h := mul_le_mul_of_nonneg_right hv' hs
    have hlt : (b/(1+b*(b-m)))*(b-m)<1 := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
      linarith
    linarith
  have hleft : u*(1-v*(b-m))≤v := by linarith [show u*(1-v*(b-m))=u-u*v*(b-m) by ring]
  have hright : v≤b*(1-v*(b-m)) := by
    have hv0 := (le_div_iff₀ hden).mp hv'
    linarith [show v*(1+b*(b-m))=v+b*(v*(b-m)) by ring,
      show b*(1-v*(b-m))=b-b*(v*(b-m)) by ring]
  exact le_of_mul_le_mul_right (hleft.trans hright) hcoeff

theorem ordered_saturation_room {m : ℝ} (hm : 0≤m) (hm1 : m<1) :
    ∃ b : ℝ, m<b ∧ b<1 ∧ m<b/(1+b*(b-m)) := by
  let b := (m+1)/2
  have hb0 : 0<b := by dsimp [b]; linarith
  have hmb : m<b := by dsimp [b]; linarith
  have hb1 : b<1 := by dsimp [b]; linarith
  have hs : 0<b-m := sub_pos.mpr hmb
  have hd : 0<1+b*(b-m) := by positivity
  have hprod : m*b<1 := calc
    _ ≤ 1*b := mul_le_mul_of_nonneg_right hm1.le hb0.le
    _ < 1 := by simpa only [one_mul] using hb1
  refine ⟨b,hmb,hb1,(lt_div_iff₀ hd).mpr ?_⟩
  nlinarith [mul_pos (sub_pos.mpr hprod) hs]

theorem physicalLineLeast_mass_cap_of_strict_anchor
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ b : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hOrd : OrderedLineMass μ)
    {C : ColdIterBath} (hn : ∀ t,0≤C.val t) (hI : Integrable C.val)
    (hMb : lineMass C<b) (hb : b≤1)
    (hSub : ∀ t,C.val t≤(physicalFreeLineUpdate μ C).val t)
    (hSmall : lineMass (physicalFreeLineUpdate μ C)≤b/(1+b*(b-lineMass C))) :
    Integrable (physicalLineLeast μ).val ∧ lineMass (physicalLineLeast μ)≤b := by
  let U := physicalFreeLineUpdate μ
  let J (n : ℕ) := (U^[n]) C
  have hZ : J 0=C := rfl
  have hS (n : ℕ) : J (n+1)=U (J n) := Function.iterate_succ_apply' U n C
  have hb0 := (lineMass_nonneg hn).trans hMb.le
  have hVn : 0≤lineMass (U C) := lineMass_nonneg (fun t=>(hn t).trans (hSub t))
  have hJ (j : ℕ) : (∀ t,C.val t≤(J j).val t) ∧ Integrable (J j).val ∧ lineMass (J j)≤b := by
    induction j with
    | zero => simpa only [hZ] using And.intro (fun t : ℝ=>le_refl (C.val t)) (And.intro hI hMb.le)
    | succ j ih =>
      rw [hS]
      have hm := physicalFreeLineUpdate_mono prior hΓ hn ih.1
      have hO := hOrd C (J j) hn ih.1 hI ih.2.1 (ih.2.2.trans hb)
      refine ⟨fun t=>(hSub t).trans (hm t),hO.1,?_⟩
      apply ordered_small_margin_step (lineMass_nonneg hn) hMb hSmall
      refine hO.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ih.2.2 _)
        (mul_nonneg ?_ hVn))
      exact lineMass_nonneg fun t=>(hn t).trans ((hSub t).trans (hm t))
  have hF (j : ℕ) : ∀ t,(physicalFreeLineIter μ j).val t≤(J j).val t := by
    induction j with
    | zero => exact hn
    | succ j ih =>
      rw [hS]
      exact physicalFreeLineUpdate_mono prior hΓ (physicalFreeLineIter_nonneg prior hΓ j) ih
  apply physicalLineLeast_mass_cap_of_depth prior hΓ hb0
  intro n
  have hFI : Integrable (physicalFreeLineIter μ n).val :=
    (hJ n).2.1.mono' (physicalFreeLineIter μ n).property.1.aestronglyMeasurable
      (Eventually.of_forall fun t=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (physicalFreeLineIter_nonneg prior hΓ n t)]
        exact hF n t)
  exact ⟨hFI,(lineMass_mono hFI (hJ n).2.1 (hF n)).trans (hJ n).2.2⟩

/-- Exact ordinary-time dilation; in particular the mass carries one
    inverse power of the rate ratio, whereas the pair action carries two. -/
def coldDilate (a : ℝ) (C : ColdIterBath) : ColdIterBath :=
  ⟨fun t=>C.val (a*t),C.property.1.comp (measurable_const.mul measurable_id),fun t=>C.property.2 (a*t)⟩

theorem coldDilate_integrable {C : ColdIterBath} {a : ℝ} (ha : 0<a) (hC : Integrable C.val) :
    Integrable (coldDilate a C).val := (integrable_comp_mul_left_iff _ ha.ne').mpr hC

theorem coldDilate_mass (C : ColdIterBath) {a : ℝ} (ha : 0<a) :
    lineMass (coldDilate a C)=lineMass C/a := by
  change (∫ t,C.val (a*t))=(∫ t,C.val t)/a
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ha),smul_eq_mul]
  ring

end SKCold
end
#print axioms SKCold.physicalLineLeast_mass_cap_of_depth
#print axioms SKCold.physicalLineLeast_mass_cap_of_super
#print axioms SKCold.physicalLineLeast_unique_capped
#print axioms SKCold.physicalLineLeast_mass_cap_of_strict_anchor
#print axioms SKCold.coldDilate_mass
