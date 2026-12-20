module
public import DLRAction


/-! Inside -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}

theorem normLocalP (μ : Measure PathP) (S h : ℝ) (K : ℝ → ℝ) :
    OutsideP S (normP μ S h K) := by
  intro y z e
  simp only [normP,lineWtP,lineActP,extLocalP K S e,e (-S) (by rw [abs_neg];exact le_abs_self _),
    e S (le_abs_self _)]

theorem glueCommP (st : S ≤ T) (z y x : PathP) :
    glueP T z (glueP S y x) = glueP S (glueP T z y) x := by
  apply Subtype.ext
  funext t
  have w : t ∈ Set.Ico (-S) S → t ∈ Set.Ico (-T) T :=
    fun r => ⟨(neg_le_neg st).trans r.1,r.2.trans_le st⟩
  by_cases j : t ∈ Set.Ico (-S) S
  · simp only [glueP,stitchP,bitP,if_pos j,if_pos (w j)]
  · simp only [glueP,stitchP,bitP,if_neg j]

theorem glueReturnP (st : S ≤ T) (z y x : PathP) :
    glueP S (glueP T z (glueP S y x)) (glueP S x y) = glueP T z y := by
  rw [← glueCommP st]
  exact congrArg (glueP T z) (congrArg Prod.fst (switchTwiceP S (y,x)))

theorem childPinP (s : 0 < S) (st : S < T) (z y x : PathP) :
    x ∈ pinSetP S (glueP T z y) ↔ (y,x) ∈ agreeP S := by
  have r : |-S| < T := by rw [abs_neg,abs_of_pos s];exact st
  have e : |S| < T := by rw [abs_of_pos s];exact st
  simp only [pinSetP,pinnedP,Set.mem_ofPred_eq,glueInside _ _ _ r,glueInside _ _ _ e,agreeP]
  exact and_congr eq_comm eq_comm

theorem outerPinP (st : S < T) (z y x : PathP) :
    glueP S y x ∈ pinSetP T z ↔ y ∈ pinSetP T z := by
  have a : -T ∉ Set.Ico (-S) S := fun w => (neg_lt_neg st).not_ge w.1
  have b : T ∉ Set.Ico (-S) S := fun w => w.2.not_ge st.le
  change (stitchP S y x (-T) = bitP z (-T) ∧ stitchP S y x T = bitP z T) ↔
    (bitP y (-T) = bitP z (-T) ∧ bitP y T = bitP z T)
  simp only [stitchP,if_neg a,if_neg b]

def twostepP (μ : Measure PathP) (T S h : ℝ) (K : ℝ → ℝ) (z : PathP) (p : TwinsP) :=
  lineWtP T h K z p.1 * lineWtP S h K (glueP T z p.1) p.2 /
    normP μ S h K (glueP T z p.1)

theorem wtOnP (h : ℝ) (K : ℝ → ℝ) {z y : PathP} (e : y ∈ pinSetP T z) :
    lineWtP T h K z y = Real.exp (lineActP T h K z y) := if_pos e

theorem wtOffP (h : ℝ) (K : ℝ → ℝ) {z y : PathP} (e : y ∉ pinSetP T z) :
    lineWtP T h K z y = 0 := if_neg e

theorem baseSupportP (μ : Measure PathP) (s : 0 < S) (st : S < T) (h : ℝ)
    (K : ℝ → ℝ) (z : PathP) :
    Function.support (twostepP μ T S h K z) ⊆ agreeP S := by
  rintro ⟨y,x⟩ w
  apply (childPinP s st z y x).mp
  by_contra u
  apply w
  simp only [twostepP,wtOffP h K u,mul_zero,zero_div]

end Marked
end
end

/-! Balance -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}

theorem baseBalanceP (μ : Measure PathP) (sk : Spectral K) (hi : Integrable K)
    (s : 0 < S) (st : S < T) (h : ℝ) (z : PathP) (p : TwinsP) (u : p ∈ agreeP S) :
    twostepP μ T S h K z (switchP S p) = twostepP μ T S h K z p := by
  rcases p with ⟨y,x⟩
  have k := (childPinP s st z y x).mpr u
  have w := (childPinP s st z (glueP S y x) (glueP S x y)).mpr
    ((switchAgreeP S (y,x)).mpr u)
  by_cases v : y ∈ pinSetP T z
  · have v' := (outerPinP st z y x).mpr v
    have e := glueOutside S (glueP T z y) x k
    have d := normLocalP μ S h K _ _ e
    have j := configOutsideP sk hi h st.le _ _ e
    rw [← glueCommP st.le] at j d
    simp only [twostepP,switchP,wtOnP h K v',wtOnP h K v,wtOnP h K w,wtOnP h K k,
      ← configGluedP sk hi h _ _ v',← configGluedP sk hi h _ _ v,
      ← configGluedP sk hi h _ _ w,← configGluedP sk hi h _ _ k,glueReturnP st.le,
      ← Real.exp_add,d]
    rw [← glueCommP st.le]
    congr 2
    linarith only [j]
  · have v' := mt (outerPinP st z y x).mp v
    simp only [twostepP,switchP,wtOffP h K v',wtOffP h K v,zero_mul,zero_div]

theorem normMeasP [IsProbabilityMeasure μ] (sk : Spectral K) (hi : Integrable K) (T h : ℝ) :
    Measurable (normP μ T h K) :=
  ((wtMeas proofGridP sk hi T h).stronglyMeasurable.integral_prod_right (ν:=μ)).measurable

theorem baseMeasP [IsProbabilityMeasure μ] (sk : Spectral K) (hi : Integrable K)
    (T S h : ℝ) (z : PathP) : Measurable (twostepP μ T S h K z) := by
  have y : Measurable (fun p : TwinsP => glueP T z p.1) :=
    (glueMeas T).comp (measurable_const.prodMk measurable_fst)
  exact (((wtMeas proofGridP sk hi T h).comp (measurable_const.prodMk measurable_fst)).mul
    ((wtMeas proofGridP sk hi S h).comp (y.prodMk measurable_snd))).div
    ((normMeasP sk hi S h).comp y)

end Marked
end
end

/-! ExchangeIntegral -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}
variable [IsProbabilityMeasure μ]

theorem baseNNP (μ : Measure PathP) (T S h : ℝ) (K : ℝ → ℝ) (z : PathP) (p : TwinsP) :
    0 ≤ twostepP μ T S h K z p :=
  div_nonneg (mul_nonneg (wtNN _ _ _ _ _) (wtNN _ _ _ _ _)) (integral_nonneg (wtNN _ _ _ _))

theorem baseMassP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (s : 0 < S) (T h : ℝ) (z y : PathP) :
    (∫ x, twostepP μ T S h K z (y,x) ∂μ) = lineWtP T h K z y := by
  simp only [twostepP]
  rw [integral_div,integral_const_mul]
  exact mul_div_cancel_right₀ _ (normPosP proofGridP a sk hi p s h _).ne'

theorem baseIntP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (s : 0 < S) (T h : ℝ) (z : PathP) :
    Integrable (twostepP μ T S h K z) (μ.prod μ) := by
  rw [integrable_prod_iff (baseMeasP sk hi T S h z).aestronglyMeasurable]
  constructor
  · exact ae_of_all _ fun y => ((wtInt (μ:=μ) proofGridP sk hi S h (glueP T z y)).const_mul
      (lineWtP T h K z y)).div_const (normP μ S h K (glueP T z y))
  · simp only [Real.norm_eq_abs,abs_of_nonneg (baseNNP _ _ _ _ _ _ _),baseMassP a p sk hi s]
    exact wtInt proofGridP sk hi T h z

theorem weightExchangeP (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (s : 0 < S) (st : S < T) (h : ℝ) (z : PathP) {F : TwinsP → ℝ} (m : Measurable F) :
    (∫ q, twostepP μ T S h K z q * F (switchP S q) ∂μ.prod μ) =
      ∫ q, twostepP μ T S h K z q * F q ∂μ.prod μ := by
  let b := twostepP μ T S h K z
  have off (q) (u : q ∉ agreeP S) : b q = 0 := by
    by_contra e
    exact u (baseSupportP μ s st h K z e)
  have lift (f : TwinsP → ℝ) : (∫ q, b q*f q ∂equalLawP μ S) =
      ∫ q, b q*f q ∂μ.prod μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q e => by rw [off q e,zero_mul]
  refine (lift (F ∘ switchP S)).symm.trans (Eq.trans ?_ (lift F))
  calc
    _ = ∫ q, b (switchP S q) * F (switchP S q) ∂equalLawP μ S := by
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ q ∂equalLawP μ S, q ∈ agreeP S from
        ae_restrict_mem (agreeMeasP S)] with q e
      rw [show b (switchP S q) = b q from baseBalanceP μ sk hi s st h z q e]
      rfl
    _ = ∫ q, b q * F q ∂(equalLawP μ S).map (switchP S) :=
      (integral_map (switchMeasP S).aemeasurable (f:=fun q => b q * F q)
        (((baseMeasP sk hi T S h z).mul m).aestronglyMeasurable)).symm
    _ = _ := by rw [freeExchangeP p]

end Marked
end
end

/-! Compatibility -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}
variable [IsProbabilityMeasure μ]

theorem jointResampleP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (s : 0 < S) (st : S < T) (h : ℝ) (z : PathP) {f : PathP → ℝ} {c : ℝ}
    (m : Measurable f) (b : ∀ y, |f y| ≤ c) :
    (∫ y, lineWtP T h K z y * condP μ S h K f (glueP T z y) ∂μ) =
    ∫ y, lineWtP T h K z y * f (glueP T z y) ∂μ := by
  let F : TwinsP → ℝ := fun q => f (glueP T z q.1)
  have fm : Measurable F := m.comp ((glueMeas T).comp (measurable_const.prodMk measurable_fst))
  have l := baseIntP a p sk hi s T h z
  have d (q) : ‖F q‖ ≤ c := by rw [Real.norm_eq_abs];exact b _
  have x := weightExchangeP p sk hi s st h z fm
  have j := l.mul_bdd (fm.comp (switchMeasP S)).aestronglyMeasurable
    (ae_of_all _ fun q => d (switchP S q))
  have k := l.mul_bdd fm.aestronglyMeasurable (ae_of_all _ d)
  simp only [Function.comp_apply] at j
  rw [integral_prod _ j,integral_prod _ k] at x
  refine Eq.trans ?_ (x.trans ?_)
  · apply integral_congr_ae
    filter_upwards with y
    simp only [F,switchP,glueCommP st.le,twostepP,condP]
    simp_rw [div_mul_eq_mul_div,mul_assoc]
    rw [integral_div,integral_const_mul,mul_div_assoc]
  · apply integral_congr_ae
    filter_upwards with y
    change (∫ w, twostepP μ T S h K z (y,w)*f (glueP T z y) ∂μ) = _
    rw [integral_mul_const,baseMassP a p sk hi s]

theorem properSpecP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (t : 0 < T) (h : ℝ) (z : PathP) {f : PathP → ℝ} (b : OutsideP T f) :
    condP μ T h K f z = f z := by
  have k := condExteriorP (μ:=μ) T h K z (fun _ => 1) f (fun y => b y z)
  simpa only [mul_one,condOneP proofGridP a sk hi p t] using k

/-- Pointwise specification compatibility for all bounded measurable observations,
    on every exterior path. No line Gibbs state is used here. -/
theorem specificationP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (s : 0 < S) (st : S ≤ T) (h : ℝ) {f : PathP → ℝ} {c : ℝ}
    (m : Measurable f) (b : ∀ y, |f y| ≤ c) :
    condP μ T h K (condP μ S h K f) = condP μ T h K f := by
  funext z
  rcases st.eq_or_lt with q|q
  · subst S
    exact properSpecP a p sk hi s h z (condLocalP _ _ _ _ _)
  · unfold condP
    exact congrArg (· / normP μ T h K z) (jointResampleP a p sk hi s q h z m b)

end Marked
end
end


#check Marked.normLocalP
#print axioms Marked.normLocalP
#check Marked.glueCommP
#print axioms Marked.glueCommP
#check Marked.glueReturnP
#print axioms Marked.glueReturnP
#check Marked.childPinP
#print axioms Marked.childPinP
#check Marked.outerPinP
#print axioms Marked.outerPinP
#check Marked.wtOnP
#print axioms Marked.wtOnP
#check Marked.wtOffP
#print axioms Marked.wtOffP
#check Marked.baseSupportP
#print axioms Marked.baseSupportP
#check Marked.baseBalanceP
#print axioms Marked.baseBalanceP
#check Marked.normMeasP
#print axioms Marked.normMeasP
#check Marked.baseMeasP
#print axioms Marked.baseMeasP
#check Marked.baseNNP
#print axioms Marked.baseNNP
#check Marked.baseMassP
#print axioms Marked.baseMassP
#check Marked.baseIntP
#print axioms Marked.baseIntP
#check Marked.weightExchangeP
#print axioms Marked.weightExchangeP
#check Marked.jointResampleP
#print axioms Marked.jointResampleP
#check Marked.properSpecP
#print axioms Marked.properSpecP
#check Marked.specificationP
#print axioms Marked.specificationP
