module
public import MomentAssignment
public import QuotaDual
public import PrintedJointOptimalLaws
public import SharpRepairParametricBorelAccount
public import SharpRepairFrontierMaps
import all SharpRepairFrontierMaps
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
@[expose] public section
open Set Function MeasureTheory Filter Topology
open scoped ENNReal Topology NNReal
namespace InvariantsUniversality.Transport.MarginalPrice
noncomputable section

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]

/-- A physical cut for the positive difference of two finite measures,
formed before any budget-dependent trimming. -/
theorem finiteMeasure_gap_cut (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] :
    ∃ D : Set X,MeasurableSet D ∧ b.restrict D≤a.restrict D ∧ a.restrict Dᶜ≤b.restrict Dᶜ := by
  let μ := a+b
  have aμ : a≤μ := Measure.le_add_right (le_refl _)
  have bμ : b≤μ := Measure.le_add_left (le_refl _)
  let r := a.rnDeriv μ
  let s := b.rnDeriv μ
  let D := {x | s x≤r x}
  have mr : Measurable r := Measure.measurable_rnDeriv _ _
  have ms : Measurable s := Measure.measurable_rnDeriv _ _
  have mD : MeasurableSet D := measurableSet_le ms mr
  have eA : μ.withDensity r=a := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le aμ)
  have eB : μ.withDensity s=b := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le bμ)
  refine ⟨D,mD,?_,?_⟩
  · rw [← eA,← eB, restrict_withDensity mD,restrict_withDensity mD]
    apply withDensity_mono
    exact (ae_restrict_iff' mD).2 (Eventually.of_forall fun _ h=>h)
  · rw [← eA,← eB,restrict_withDensity mD.compl,restrict_withDensity mD.compl]
    apply withDensity_mono
    exact (ae_restrict_iff' mD.compl).2 (Eventually.of_forall fun _ h=>le_of_not_ge h)

theorem restrict_measureReal_le_of_restrict_le {a b : Measure X} [IsFiniteMeasure b]
    {D E : Set X} (mE : MeasurableSet E) (h : a.restrict D≤b.restrict D) :
    a.real (E∩D)≤b.real (E∩D) := by
  have ha : (a.restrict D) E≤(b.restrict D) E := h E
  rw [Measure.restrict_apply mE,Measure.restrict_apply mE] at ha
  exact ENNReal.toReal_mono (measure_ne_top b _) ha

theorem finiteMeasure_split_real (a : Measure X) [IsFiniteMeasure a] {D E : Set X}
    (mD : MeasurableSet D) (mE : MeasurableSet E) :
    a.real (E∩D)+a.real (E∩Dᶜ)=a.real E := by
  have h := congrArg (fun q : Measure X=>q.real E) (Measure.restrict_add_restrict_compl (μ:=a) mD)
  simpa only [Measure.real,Measure.add_apply,Measure.restrict_apply mE,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using h

theorem finiteMeasure_gap_cut_max {a b : Measure X} [IsFiniteMeasure a] [IsFiniteMeasure b]
    {D E : Set X} (mD : MeasurableSet D) (mE : MeasurableSet E)
    (ab : b.restrict D≤a.restrict D) (ba : a.restrict Dᶜ≤b.restrict Dᶜ) :
    a.real E-b.real E≤a.real D-b.real D := by
  have d1 := restrict_measureReal_le_of_restrict_le mE ba
  have d2 := restrict_measureReal_le_of_restrict_le mE.compl ab
  have a1 := finiteMeasure_split_real a mD mE
  have b1 := finiteMeasure_split_real b mD mE
  have a2 := finiteMeasure_split_real a mE mD
  have b2 := finiteMeasure_split_real b mE mD
  rw [inter_comm D E,inter_comm D Eᶜ] at a2 b2
  linarith

/-- Every dominated target marginal is lifted by an actual smaller
source law, using its Radon--Nikodym density on the observed coordinate. -/
theorem lift_dominated_marginal (p : S→X) (mp : Measurable p)
    (η : Measure S) [IsFiniteMeasure η] (u : Measure X) (hu : u≤η.map p) :
    ∃ η' : Measure S,η'≤η ∧ η'.map p=u := by
  let _ := isFiniteMeasure_of_le _ hu
  let r := u.rnDeriv (η.map p)
  let η' := η.withDensity (r∘p)
  have mr : Measurable r := Measure.measurable_rnDeriv _ _
  have e : (η.map p).withDensity r=u :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hu)
  have le : r≤ᵐ[η.map p] 1 := Measure.rnDeriv_le_one_of_le hu
  have ll : ∀ᵐ s∂η,r (p s)≤1 := (ae_map_iff mp.aemeasurable (measurableSet_le mr measurable_const)).1 le
  refine ⟨η', (withDensity_mono (show r∘p≤ᵐ[η] 1 from ll)).trans_eq withDensity_one,?_⟩
  rw [← e]
  ext E mE
  rw [Measure.map_apply mp mE,withDensity_apply _ (mp mE),withDensity_apply _ mE,
    setLIntegral_map mE mr mp]
  rfl

theorem physical_one_marginal_thin (p : S→X) (mp : Measurable p)
    (η : Measure S) [IsFiniteMeasure η] (b : Measure X) [IsFiniteMeasure b] :
    ∃ (η' : Measure S) (D : Set X),η'≤η ∧ η'.map p≤b ∧ MeasurableSet D ∧
      η.real univ-η'.real univ=(η.map p).real D-b.real D ∧
      ∀ E,MeasurableSet E→(η.map p).real E-b.real E≤(η.map p).real D-b.real D := by
  let a := η.map p
  obtain ⟨D,mD,ab,ba⟩ := finiteMeasure_gap_cut a b
  let u := b.restrict D+a.restrict Dᶜ
  have ua : u≤a :=
    (add_le_add_left ab _).trans_eq (Measure.restrict_add_restrict_compl (μ:=a) mD)
  have ub : u≤b :=
    (add_le_add_right ba _).trans_eq (Measure.restrict_add_restrict_compl (μ:=b) mD)
  obtain ⟨η',hη',eη'⟩ := lift_dominated_marginal p mp η u ua
  refine ⟨η',D,hη',by rw [eη']; exact ub,mD,?_,fun E mE=>finiteMeasure_gap_cut_max mD mE ab ba⟩
  have e₁ : η.real univ=a.real univ := by simp [a,Measure.real,Measure.map_apply mp MeasurableSet.univ]
  have e₂ : η'.real univ=u.real univ := by
    simp [← eη',Measure.real,Measure.map_apply mp MeasurableSet.univ]
  have e₃ : a.real univ=a.real D+a.real Dᶜ := by
    simpa only [univ_inter] using (finiteMeasure_split_real a mD MeasurableSet.univ).symm
  have e₄ : u.real univ=b.real D+a.real Dᶜ := by
    simp only [u,Measure.real,Measure.add_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change η.real univ-η'.real univ=a.real D-b.real D
  rw [e₁,e₂,e₃,e₄]
  ring


theorem measureReal_mono_of_le {a b : Measure X} [IsFiniteMeasure b] (h : a≤b) (D : Set X) :
    a.real D≤b.real D :=
  ENNReal.toReal_mono (measure_ne_top b D) (h D)

theorem physIntegrable_unit (a : Measure X) [IsFiniteMeasure a]
    {w : X→ℝ} (mw : Measurable w) (bw : ∀ x,0≤w x ∧ w x≤1) : Integrable w a :=
  Integrable.of_bound mw.aestronglyMeasurable 1 (Eventually.of_forall fun x=>by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (bw x).1] using (bw x).2)

theorem physUnit_loss (a b : Measure X) [IsFiniteMeasure a] (hb : b≤a)
    {w : X→ℝ} (mw : Measurable w) (bw : ∀ x,0≤w x ∧ w x≤1) :
    (∫ x,w x ∂a)-(∫ x,w x ∂b)≤a.real univ-b.real univ := by
  let _ : IsFiniteMeasure b := isFiniteMeasure_of_le _ hb
  let _ : IsFiniteMeasure (a-b) := isFiniteMeasure_of_le _ Measure.sub_le
  have ee : (a-b)+b=a := Measure.sub_add_cancel_of_le hb
  have ir := integral_add_measure (physIntegrable_unit (a-b) mw bw)
    (physIntegrable_unit b mw bw)
  rw [ee] at ir
  have le := integral_mono (physIntegrable_unit (a-b) mw bw)
    (integrable_const (1:ℝ)) (fun x=>(bw x).2)
  simp only [integral_const,smul_eq_mul,mul_one] at le
  have er := congrArg (fun c : Measure X=>c.real univ) ee
  have er' : (a-b).real univ+b.real univ=a.real univ := by
    simpa only [Measure.real,Measure.add_apply,MeasurableSet.univ,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using er
  linarith

theorem physical_two_marginal_thin {Y : Type*} [MeasurableSpace Y]
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    (η : Measure S) [IsFiniteMeasure η] (a : Measure X) [IsFiniteMeasure a]
    (b : Measure Y) [IsFiniteMeasure b] {w : S→ℝ}
    (mw : Measurable w) (bw : ∀ x,0≤w x ∧ w x≤1) :
    ∃ (η' : Measure S) (D : Set X) (E : Set Y),η'≤η ∧ η'.map p≤a ∧ η'.map q≤b ∧
      MeasurableSet D ∧ MeasurableSet E ∧
      (∫ s,w s ∂η) - ((η.map p).real D-a.real D+((η.map q).real E-b.real E))≤∫ s,w s ∂η' := by
  obtain ⟨η₁,D,hη₁,pa,mD,eη₁,_⟩ := physical_one_marginal_thin p mp η a
  let _ : IsFiniteMeasure η₁ := isFiniteMeasure_of_le _ hη₁
  obtain ⟨η₂,E',hη₂,qb,_mE',eη₂,_⟩ := physical_one_marginal_thin q mq η₁ b
  obtain ⟨E,mE,ab,ba⟩ := finiteMeasure_gap_cut (η.map q) b
  refine ⟨η₂,D,E,hη₂.trans hη₁,(Measure.map_mono hη₂ mp).trans pa,qb,mD,mE,?_⟩
  have h₁ := measureReal_mono_of_le (Measure.map_mono hη₁ mq) E'
  have h₂ := finiteMeasure_gap_cut_max mE _mE' ab ba
  have h₃ := physUnit_loss η η₁ hη₁ mw bw
  have h₄ := physUnit_loss η₁ η₂ hη₂ mw bw
  linarith
#print axioms physical_two_marginal_thin

open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.Transport.Quotas
open scoped BigOperators

variable (μ : Measure X) [IsFiniteMeasure μ]

def rawUnitPrice (f : X→ℝ) (bf : ∀ x,0≤f x ∧ f x≤1) : DominatedRawRow μ :=
  dominatedRawRow_of_law μ (μ.withDensity (fun x=>ENNReal.ofReal (f x)))
    (by simpa only [withDensity_one] using
      (withDensity_mono (μ:=μ) (g := (1 : X→ℝ≥0∞))
        (Eventually.of_forall fun x=>by simpa using ENNReal.ofReal_le_ofReal (bf x).2 :
          (fun x=>ENNReal.ofReal (f x))≤ᵐ[μ] 1)))

def rawPriceDensity (u : DominatedRawRow μ) (x : X) : ℝ :=
  min 1 (((u.law μ).rnDeriv μ x).toReal)

theorem measurable_rawPriceDensity (u : DominatedRawRow μ) :
    Measurable (rawPriceDensity μ u) :=
  measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem rawPriceDensity_bound (u : DominatedRawRow μ) (x : X) :
    0≤rawPriceDensity μ u x ∧ rawPriceDensity μ u x≤1 :=
  ⟨le_min (by norm_num) ENNReal.toReal_nonneg,min_le_left _ _⟩

theorem rawPriceDensity_ae (u : DominatedRawRow μ) :
    rawPriceDensity μ u =ᵐ[μ] fun x=>((u.law μ).rnDeriv μ x).toReal := by
  filter_upwards [Measure.rnDeriv_le_one_of_le (u.law_le μ)] with x hx
  exact min_eq_right (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx)

theorem rawPriceDensity_budget (u : DominatedRawRow μ) (a : X→ℝ) :
    (∫ x,rawPriceDensity μ u x*a x ∂μ)=∫ x,a x ∂u.law μ := by
  refine (integral_congr_ae ((rawPriceDensity_ae μ u).mono fun x hx=>by rw [hx])).trans ?_
  exact integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le (u.law_le μ))

theorem rawUnitPrice_law (f : X→ℝ) (bf : ∀ x,0≤f x ∧ f x≤1) :
    (rawUnitPrice μ f bf).law μ=μ.withDensity (fun x=>ENNReal.ofReal (f x)) :=
  dominatedRawRow_of_law_exact _ _ _

theorem rawUnitPrice_ae {f : X→ℝ} (mf : Measurable f) (bf : ∀ x,0≤f x ∧ f x≤1) :
    rawPriceDensity μ (rawUnitPrice μ f bf)=ᵐ[μ] f := by
  refine (rawPriceDensity_ae μ _).trans ?_
  rw [rawUnitPrice_law]
  have e := Measure.rnDeriv_withDensity μ mf.ennreal_ofReal
  exact e.mono fun x hx=>by simp only [hx,ENNReal.toReal_ofReal (bf x).1]

theorem continuous_rawPrice_moment_bounded (a : X→ℝ) (ma : Measurable a)
    (ba : ∀ x,0≤a x ∧ a x≤1) :
    Continuous (fun u : DominatedRawRow μ=>∫ x,a x ∂u.law μ) := by
  have e (u : DominatedRawRow μ) : (∫ x,a x ∂u.law μ)=
      (∫⁻ x,ENNReal.ofReal (a x) ∂u.law μ).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal (physIntegrable_unit _ ma ba)
      (Eventually.of_forall fun x=>(ba x).1),
      ENNReal.toReal_ofReal (integral_nonneg fun x=>(ba x).1)]
  simp only [e]
  exact DominatedRawRow.continuous_integral_nonnegative μ _ ma.ennreal_ofReal
    (fun x=>by simpa using ENNReal.ofReal_le_ofReal (ba x).2)

theorem continuous_rawPrice_moment (a : X→ℝ) (ma : Measurable a) (ia : Integrable a μ)
    (ba : ∀ x,0≤a x) : Continuous (fun u : DominatedRawRow μ=>∫ x,a x ∂u.law μ) := by
  let trunc (n : ℕ) (x : X) := min (a x) ((n:ℝ)+1)
  have tm (n : ℕ) : Measurable (trunc n) := ma.min measurable_const
  have tp (n : ℕ) (x : X) : 0≤trunc n x :=
    le_min (ba x) (by positivity)
  have tl (n : ℕ) (x : X) : trunc n x≤a x := min_le_left _ _
  have ti (n : ℕ) : Integrable (trunc n) μ := by
    exact ia.mono' (tm n).aestronglyMeasurable (Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (tp n x)]
      exact tl n x)
  have ct (n : ℕ) : Continuous (fun u : DominatedRawRow μ=>∫ x,trunc n x ∂u.law μ) := by
    let b (x : X) := trunc n x/((n:ℝ)+1)
    have mb : Measurable b := (tm n).div_const _
    have nn : (0:ℝ)<(n:ℝ)+1 := by positivity
    have bb (x : X) : 0≤b x ∧ b x≤1 :=
      ⟨div_nonneg (tp n x) nn.le,(div_le_one nn).2 (min_le_right _ _)⟩
    have h := (continuous_const (y:=((n:ℝ)+1))).mul (continuous_rawPrice_moment_bounded μ b mb bb)
    refine h.congr ?_
    intro u
    change ((n:ℝ)+1)*(∫ x,b x ∂u.law μ)=∫ x,trunc n x ∂u.law μ
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by
      dsimp [b]
      field_simp
  refine TendstoUniformly.continuous (p:=atTop) ?_ (Frequently.of_forall ct)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε εp
  have lim : Tendsto (fun n=>∫ x,trunc n x ∂μ) atTop (𝓝 (∫ x,a x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence a (fun n=>(tm n).aestronglyMeasurable) ia
    · exact fun n=>Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (tp n x)]; exact tl n x
    · refine Eventually.of_forall fun x=>tendsto_const_nhds.congr' ?_
      obtain ⟨n,hn⟩ := exists_nat_ge (a x)
      filter_upwards [eventually_ge_atTop n] with j hj
      have hj' : (n:ℝ)≤(j:ℝ) := by exact_mod_cast hj
      exact (min_eq_left (hn.trans (hj'.trans (le_add_of_nonneg_right (by norm_num))))).symm
  filter_upwards [Metric.tendsto_nhds.mp lim ε εp] with n hn u
  have au := ia.mono_measure (u.law_le μ)
  have tu := (ti n).mono_measure (u.law_le μ)
  have hn' : (∫ x,a x ∂μ)-(∫ x,trunc n x ∂μ)<ε :=
    (le_abs_self ((∫ x,a x ∂μ)-(∫ x,trunc n x ∂μ))).trans_lt (by simpa [Real.dist_eq,abs_sub_comm] using hn)
  have le := integral_mono_measure (u.law_le μ)
    (Eventually.of_forall fun x=>sub_nonneg.mpr (tl n x)) (ia.sub (ti n))
  rw [integral_sub au tu,integral_sub ia (ti n)] at le
  have uu := integral_mono tu au (tl n)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr uu)]
  exact le.trans_lt hn'

#print axioms continuous_rawPrice_moment

variable {Y : Type*} [MeasurableSpace Y]

/-- The actual cone of countably additive laws in the printed setup.
Only the two marginals have fixed reference measures. -/
structure SolidMarginalCone (p : S→X) (q : S→Y) (μ : Measure X) (ν : Measure Y) where
  laws : Set (Measure S)
  finite_mem : ∀ η∈laws,IsFiniteMeasure η
  zero_mem : 0∈laws
  add_mem : ∀ a∈laws,∀ b∈laws,a+b∈laws
  smul_mem : ∀ η∈laws,∀ c : ℝ≥0∞,c≠∞→c•η∈laws
  solid : ∀ η∈laws,∀ ρ≤η,ρ∈laws
  first_ac : ∀ η∈laws,(η.map p)≪μ
  second_ac : ∀ η∈laws,(η.map q)≪ν

/-- Measurable positive budgets, as in the original L¹ cones. -/
def PositiveBudget (μ : Measure X) :=
  {a : X→ℝ // Measurable a ∧ Integrable a μ ∧ ∀ x,0≤a x}

def budgetLaw {μ : Measure X} (a : PositiveBudget μ) : Measure X :=
  μ.withDensity fun x=>ENNReal.ofReal (a.1 x)

instance {μ : Measure X} (a : PositiveBudget μ) : IsFiniteMeasure (budgetLaw a) := by
  constructor
  rw [budgetLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall a.2.2.2)).mp a.2.2.1.2

theorem integral_budgetLaw {μ : Measure X} (a : PositiveBudget μ) (f : X→ℝ) :
    (∫ x,f x ∂budgetLaw a)=∫ x,f x*a.1 x ∂μ := by
  have ht : ∀ᵐ x∂μ,ENNReal.ofReal (a.1 x)<∞ := Eventually.of_forall fun _=>by simp
  rw [budgetLaw,integral_withDensity_eq_integral_toReal_smul a.2.1.ennreal_ofReal ht]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by simp only [ENNReal.toReal_ofReal (a.2.2.2 x),smul_eq_mul,mul_comm]

def rawPriceCost (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : PositiveBudget μ) (b : PositiveBudget ν)
    (u : DominatedRawRow μ×DominatedRawRow ν) : ℝ :=
  (∫ x,a.1 x ∂u.1.law μ)+(∫ y,b.1 y ∂u.2.law ν)

def physicalCover {p : S→X} {q : S→Y} {μ : Measure X} {ν : Measure Y}
    (H : SolidMarginalCone p q μ ν) (w : S→ℝ) (f : X→ℝ) (g : Y→ℝ) : Prop :=
  ∀ η∈H.laws,∀ᵐ s∂η,w s≤f (p s)+g (q s)

theorem map_integrable_unit {p : S→X} (mp : Measurable p)
    (η : Measure S) [IsFiniteMeasure η] {f : X→ℝ} (mf : Measurable f)
    (bf : ∀ x,0≤f x ∧ f x≤1) :
    (∫ x,f x ∂η.map p)=∫ s,f (p s) ∂η :=
  integral_map mp.aemeasurable (physIntegrable_unit _ mf bf).aestronglyMeasurable

theorem physicalCover_iff_all_integrals
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} (H : SolidMarginalCone p q μ ν)
    {w : S→ℝ} (mw : Measurable w) (bw : ∀ x,0≤w x ∧ w x≤1)
    {f : X→ℝ} {g : Y→ℝ} (mf : Measurable f) (mg : Measurable g)
    (bf : ∀ x,0≤f x ∧ f x≤1) (bg : ∀ y,0≤g y ∧ g y≤1) :
    physicalCover H w f g ↔ ∀ η∈H.laws,(∫ s,w s ∂η)≤
      (∫ x,f x ∂η.map p)+(∫ y,g y ∂η.map q) := by
  have fi (η : Measure S) [IsFiniteMeasure η] :=
    physIntegrable_unit η (w:=fun s=>f (p s)) (mf.comp mp) (fun s=>bf (p s))
  have gi (η : Measure S) [IsFiniteMeasure η] :=
    physIntegrable_unit η (w:=fun s=>g (q s)) (mg.comp mq) (fun s=>bg (q s))
  constructor
  · intro h η hη
    let _ : IsFiniteMeasure η := H.finite_mem η hη
    rw [map_integrable_unit mp η mf bf,map_integrable_unit mq η mg bg,
      ← integral_add (fi η) (gi η)]
    exact integral_mono_ae (physIntegrable_unit _ mw bw) ((fi η).add (gi η)) (h η hη)
  · intro h η hη
    let _ : IsFiniteMeasure η := H.finite_mem η hη
    apply ae_le_of_forall_setIntegral_le (physIntegrable_unit _ mw bw) ((fi η).add (gi η))
    intro D mD _hD
    have hi := h (η.restrict D) (H.solid _ hη _ Measure.restrict_le_self)
    rwa [map_integrable_unit mp _ mf bf,map_integrable_unit mq _ mg bg,
      ← integral_add (fi (η.restrict D)) (gi (η.restrict D))] at hi

theorem physical_weakDual_unit
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} (H : SolidMarginalCone p q μ ν)
    (a : PositiveBudget μ) (b : PositiveBudget ν)
    {w : S→ℝ} (mw : Measurable w) (bw : ∀ x,0≤w x ∧ w x≤1)
    {f : X→ℝ} {g : Y→ℝ} (mf : Measurable f) (mg : Measurable g)
    (bf : ∀ x,0≤f x ∧ f x≤1) (bg : ∀ y,0≤g y ∧ g y≤1)
    (hc : physicalCover H w f g)
    {η : Measure S} (hη : η∈H.laws) (hpa : η.map p≤budgetLaw a)
    (hqb : η.map q≤budgetLaw b) :
    (∫ s,w s ∂η)≤(∫ x,f x*a.1 x ∂μ)+(∫ y,g y*b.1 y ∂ν) := by
  have h := (physicalCover_iff_all_integrals mp mq H mw bw mf mg bf bg).1 hc _ hη
  rw [← integral_budgetLaw,← integral_budgetLaw]
  exact h.trans (add_le_add
    (integral_mono_measure hpa (Eventually.of_forall fun x=>(bf x).1)
      (physIntegrable_unit _ mf bf))
    (integral_mono_measure hqb (Eventually.of_forall fun y=>(bg y).1)
      (physIntegrable_unit _ mg bg)))

theorem continuous_integral_ac_price {a : Measure X} [IsFiniteMeasure a] (ha : a≪μ) :
    Continuous (fun u : DominatedRawRow μ=>∫ x,rawPriceDensity μ u x ∂a) := by
  let z (x : X) := (a.rnDeriv μ x).toReal
  have mz : Measurable z := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have iz : Integrable z μ := by
    simpa only [z,mul_one] using (integrable_toReal_rnDeriv_mul_iff ha (f:=fun _=>(1:ℝ))).2
      (integrable_const _)
  have e (u : DominatedRawRow μ) : (∫ x,rawPriceDensity μ u x ∂a) =
      ∫ x,z x ∂u.law μ := by
    rw [← integral_toReal_rnDeriv_mul ha,← rawPriceDensity_budget]
    apply integral_congr_ae
    exact Eventually.of_forall fun _=>mul_comm _ _
  simp only [e]
  exact continuous_rawPrice_moment μ z mz iz (fun _=>ENNReal.toReal_nonneg)

theorem rawPrice_affine (u v : DominatedRawRow μ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hab : a+b=1) :
    ∃ z : DominatedRawRow μ,∀ (η : Measure X) [IsFiniteMeasure η],η≪μ→
      (∫ x,rawPriceDensity μ z x ∂η)=
      a*(∫ x,rawPriceDensity μ u x ∂η)+b*(∫ x,rawPriceDensity μ v x ∂η) := by
  let r : Measure X := ENNReal.ofReal a • u.law μ+ENNReal.ofReal b • v.law μ
  have sm {f g : Measure X} (h : f≤g) (c : ℝ≥0∞) : c•f≤c•g := by
    intro D
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h D) (zero_le : 0≤c)
  have h : r≤μ := by
    calc
      r≤ENNReal.ofReal a • μ+ENNReal.ofReal b • μ :=
        add_le_add (sm (u.law_le μ) _) (sm (v.law_le μ) _)
      _=μ := by rw [← add_smul,← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one,one_smul]
  refine ⟨dominatedRawRow_of_law μ r h,?_⟩
  intro ξ _ hξ
  let d (x : X) := (ξ.rnDeriv μ x).toReal
  have id : Integrable d μ := by
    simpa only [d,mul_one] using (integrable_toReal_rnDeriv_mul_iff hξ (f:=fun _=>(1:ℝ))).2
      (integrable_const _)
  have e (t : DominatedRawRow μ) : (∫ x,rawPriceDensity μ t x ∂ξ)=∫ x,d x ∂t.law μ := by
    rw [← integral_toReal_rnDeriv_mul hξ,← rawPriceDensity_budget]
    apply integral_congr_ae
    exact Eventually.of_forall fun _=>mul_comm _ _
  simp only [e,dominatedRawRow_of_law_exact,r]
  rw [integral_add_measure ((id.mono_measure (u.law_le μ)).smul_measure (by simp))
    ((id.mono_measure (v.law_le μ)).smul_measure (by simp)),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  rfl

#print axioms physicalCover_iff_all_integrals
#print axioms rawPrice_affine

theorem rawPrice_cost_as_law (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a : PositiveBudget μ) (b : PositiveBudget ν)
    (u : DominatedRawRow μ×DominatedRawRow ν) :
    rawPriceCost μ ν a b u=(∫ x,rawPriceDensity μ u.1 x ∂budgetLaw a)+
      (∫ y,rawPriceDensity ν u.2 y ∂budgetLaw b) := by
  simp only [rawPriceCost,integral_budgetLaw,rawPriceDensity_budget]

theorem rawUnitPrice_integral (μ : Measure X) [IsFiniteMeasure μ] {f : X→ℝ}
    (mf : Measurable f) (bf : ∀ x,0≤f x ∧ f x≤1) {a : Measure X} (ha : a≪μ) :
    (∫ x,rawPriceDensity μ (rawUnitPrice μ f bf) x ∂a)=∫ x,f x ∂a :=
  integral_congr_ae (ha.ae_le (rawUnitPrice_ae μ mf bf))

/-- Finite rational combinations of test laws are themselves actual members
of the same physical cone; the Bochner score reads back the finite price. -/
theorem quotaWeight_actual_measure {p : S→X} {q : S→Y}
    {μ : Measure X} {ν : Measure Y} (H : SolidMarginalCone p q μ ν)
    (r : {η // η∈H.laws}→₀ℚ) (hr : ∀ j,0≤r j) :
    ∃ η∈H.laws, ∀ (w : S→ℝ), (∀ j : {η // η∈H.laws},Integrable w j.1)→
      (∫ s,w s ∂η)=quotaWeight r (fun j=>∫ s,w s ∂j.1) := by
  classical
  let m (j : {η // η∈H.laws}) : Measure S := ENNReal.ofReal (r j : ℝ) • j.1
  have mm (j : {η // η∈H.laws}) : m j∈H.laws :=
    H.smul_mem _ j.2 _ (by simp)
  have hs (F : Finset {η // η∈H.laws}) : (∑ j∈F,m j)∈H.laws := by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using H.zero_mem
    | insert j F hj ih =>
      rw [Finset.sum_insert hj]
      exact H.add_mem _ (mm j) _ ih
  refine ⟨∑ j∈r.support,m j,hs _,?_⟩
  intro w hw
  rw [integral_finsetSum_measure (fun j _=>(hw j).smul_measure (by simp))]
  simp only [integral_smul_measure,quotaWeight,Finsupp.sum,Rat.smul_def,smul_eq_mul,
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (hr _))]

def feasibleUnitPrices {p : S→X} {q : S→Y} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (H : SolidMarginalCone p q μ ν) (w : S→ℝ) :
    Set (DominatedRawRow μ×DominatedRawRow ν) :=
  {u | physicalCover H w (rawPriceDensity μ u.1) (rawPriceDensity ν u.2)}

def feasibleConeScores {p : S→X} {q : S→Y} {μ : Measure X} {ν : Measure Y}
    (H : SolidMarginalCone p q μ ν) (w : S→ℝ) (a : PositiveBudget μ) (b : PositiveBudget ν) :
    Set ℝ :=
  {v | ∃ η∈H.laws,η.map p≤budgetLaw a ∧ η.map q≤budgetLaw b ∧ v=∫ s,w s ∂η}

theorem feasibleUnitPrices_closed
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : SolidMarginalCone p q μ ν) {w : S→ℝ} (mw : Measurable w)
    (bw : ∀ x,0≤w x ∧ w x≤1) :
    IsClosed (feasibleUnitPrices H w) := by
  let J := {η // η∈H.laws}
  let _ (j : J) : IsFiniteMeasure j.1 := H.finite_mem j.1 j.2
  let A (j : J) := {u : DominatedRawRow μ×DominatedRawRow ν |
    (∫ s,w s ∂j.1)≤(∫ x,rawPriceDensity μ u.1 x ∂j.1.map p)+
      (∫ y,rawPriceDensity ν u.2 y ∂j.1.map q)}
  have h : feasibleUnitPrices H w=⋂ j,A j := by
    ext u
    rw [mem_iInter]
    exact (physicalCover_iff_all_integrals mp mq H mw bw (measurable_rawPriceDensity μ u.1)
      (measurable_rawPriceDensity ν u.2) (rawPriceDensity_bound μ u.1)
      (rawPriceDensity_bound ν u.2)).trans ⟨fun h j=>h j.1 j.2,fun h η hη=>h ⟨η,hη⟩⟩
  rw [h]
  exact isClosed_iInter fun j=>isClosed_le continuous_const
    (((continuous_integral_ac_price μ (H.first_ac j.1 j.2)).comp continuous_fst).add
      ((continuous_integral_ac_price ν (H.second_ac j.1 j.2)).comp continuous_snd))

/-- Attained unit prices and literal physical primal supremum on the
arbitrary-measurable-space countably additive cone. -/
theorem physical_unit_marginal_price
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : SolidMarginalCone p q μ ν) (a : PositiveBudget μ) (b : PositiveBudget ν)
    {w : S→ℝ} (mw : Measurable w) (bw : ∀ s,0≤w s ∧ w s≤1) :
    ∃ u ∈ feasibleUnitPrices H w, IsLUB (feasibleConeScores H w a b) (rawPriceCost μ ν a b u) ∧
      ∀ v ∈ feasibleUnitPrices H w,rawPriceCost μ ν a b u≤rawPriceCost μ ν a b v := by
  classical
  let J := {η // η∈H.laws}
  let B := DominatedRawRow μ×DominatedRawRow ν
  let _ (j : J) : IsFiniteMeasure j.1 := H.finite_mem j.1 j.2
  have b1x (_x : X) : (0:ℝ)≤1 ∧ (1:ℝ)≤1 := ⟨zero_le_one,le_rfl⟩
  have b1y (_y : Y) : (0:ℝ)≤1 ∧ (1:ℝ)≤1 := ⟨zero_le_one,le_rfl⟩
  let base : B := (rawUnitPrice μ (fun _=>1) b1x,rawUnitPrice ν (fun _=>1) b1y)
  let _ : Nonempty B := ⟨base⟩
  let G (j : J) (u : B) := (∫ x,rawPriceDensity μ u.1 x ∂j.1.map p)+
    (∫ y,rawPriceDensity ν u.2 y ∂j.1.map q)
  let c (j : J) := ∫ s,w s ∂j.1
  let obj (u : B) := -rawPriceCost μ ν a b u
  have Gc (j : J) : Continuous (G j) :=
    ((continuous_integral_ac_price μ (H.first_ac j.1 j.2)).comp continuous_fst).add
      ((continuous_integral_ac_price ν (H.second_ac j.1 j.2)).comp continuous_snd)
  have oc : Continuous obj := (((continuous_rawPrice_moment μ a.1 a.2.1 a.2.2.1
      a.2.2.2).comp continuous_fst).add ((continuous_rawPrice_moment ν b.1 b.2.1
      b.2.2.1 b.2.2.2).comp continuous_snd)).neg
  have mix : JointQuotaMix (fun j : Option J=>j.elim obj G) := by
    intro u v k l hk hl hkl
    obtain ⟨u',h1⟩ := rawPrice_affine μ u.1 v.1 k l hk hl hkl
    obtain ⟨v',h2⟩ := rawPrice_affine ν u.2 v.2 k l hk hl hkl
    refine ⟨(u',v'),?_⟩
    intro j
    cases j with
    | none =>
      have e1 := h1 (budgetLaw a) (withDensity_absolutelyContinuous _ _)
      have e2 := h2 (budgetLaw b) (withDensity_absolutelyContinuous _ _)
      simp only [Option.elim_none,obj,rawPrice_cost_as_law]
      linarith
    | some i =>
      have e1 := h1 (i.1.map p) (H.first_ac i.1 i.2)
      have e2 := h2 (i.1.map q) (H.second_ac i.1 i.2)
      simp only [Option.elim_some,G]
      linarith
  have eq (u : B) : (∀ i,c i≤G i u) ↔ u∈feasibleUnitPrices H w := by
    change (∀ i,c i≤G i u) ↔ physicalCover H w _ _
    rw [physicalCover_iff_all_integrals mp mq H mw bw (measurable_rawPriceDensity μ u.1)
      (measurable_rawPriceDensity ν u.2) (rawPriceDensity_bound μ u.1)
      (rawPriceDensity_bound ν u.2)]
    exact ⟨fun h i hi=>h ⟨i,hi⟩,fun h i=>h _ i.2⟩
  have baseCov : base∈feasibleUnitPrices H w := by
    apply (eq base).1
    intro j
    simp only [G,base,rawUnitPrice_integral μ (f:=fun _=>1) measurable_const b1x (H.first_ac j.1 j.2),
      rawUnitPrice_integral ν (f:=fun _=>1) measurable_const b1y (H.second_ac j.1 j.2)]
    rw [map_integrable_unit mp j.1 measurable_const b1x,
      map_integrable_unit mq j.1 measurable_const b1y]
    have h : (∫ s,w s ∂j.1)≤∫ _s : S,1 ∂j.1 :=
      integral_mono (physIntegrable_unit _ mw bw) (integrable_const _) (fun s=>(bw s).2)
    have h' : 0≤∫ _s : S,(1:ℝ) ∂j.1 := integral_nonneg (fun _=>zero_le_one)
    exact h.trans (by change (∫ _s : S,1 ∂j.1)≤(∫ _s : S,1 ∂j.1)+(∫ _s : S,1 ∂j.1); linarith)
  obtain ⟨u,hu,hmax,hdual⟩ := compact_quota_constrained_max_eq_rational_inf G c obj
    (fun j=>(Gc j).upperSemicontinuous) oc.upperSemicontinuous mix ⟨base,(eq base).2 baseCov⟩
  have weak (v : B) (hv : v∈feasibleUnitPrices H w) :
      rawPriceCost μ ν a b v∈upperBounds (feasibleConeScores H w a b) := by
    rintro z ⟨η,hη,pa,qb,rfl⟩
    rw [rawPriceCost,← rawPriceDensity_budget,← rawPriceDensity_budget]
    exact physical_weakDual_unit mp mq H a b mw bw (measurable_rawPriceDensity μ v.1)
      (measurable_rawPriceDensity ν v.2) (rawPriceDensity_bound μ v.1)
      (rawPriceDensity_bound ν v.2) hv hη pa qb
  refine ⟨u,(eq u).1 hu,⟨weak u ((eq u).1 hu),?_⟩,?_⟩
  · intro d hd
    suffices h : -d≤obj u by dsimp [obj] at h; linarith
    apply hdual.2
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨η,hη,eη⟩ := quotaWeight_actual_measure H r hr
    let _ : IsFiniteMeasure η := H.finite_mem η hη
    obtain ⟨η',D,E,leη,pa,qb,mD,mE,hscore⟩ :=
      physical_two_marginal_thin mp mq η (budgetLaw a) (budgetLaw b) mw bw
    have hi : ∫ s,w s ∂η'∈feasibleConeScores H w a b :=
      ⟨η',H.solid _ hη _ leη,pa,qb,rfl⟩
    let f : X→ℝ := D.indicator fun _=>1
    let g : Y→ℝ := E.indicator fun _=>1
    have mf : Measurable f := measurable_const.indicator mD
    have mg : Measurable g := measurable_const.indicator mE
    have bf (x : X) : 0≤f x ∧ f x≤1 := by by_cases h : x∈D <;> simp [f,h]
    have bg (y : Y) : 0≤g y ∧ g y≤1 := by by_cases h : y∈E <;> simp [g,h]
    let z : B := (rawUnitPrice μ f bf,rawUnitPrice ν g bg)
    have qg (j : J) : G j z=∫ s,(f (p s)+g (q s)) ∂j.1 := by
      dsimp only [G,z]
      rw [rawUnitPrice_integral μ mf bf (H.first_ac j.1 j.2),
        rawUnitPrice_integral ν mg bg (H.second_ac j.1 j.2),
        map_integrable_unit mp j.1 mf bf,map_integrable_unit mq j.1 mg bg,
        ← integral_add (physIntegrable_unit _ (w:=fun s=>f (p s))
          (mf.comp mp) (fun x=>bf (p x))) (physIntegrable_unit _ (w:=fun s=>g (q s))
          (mg.comp mq) (fun x=>bg (q x)))]
    have qsum : quotaWeight r (fun j=>G j z)=
        (∫ x,f x ∂η.map p)+(∫ y,g y ∂η.map q) := by
      simp only [qg]
      rw [← eη (fun s=>f (p s)+g (q s)) (fun j=>(physIntegrable_unit _ (w:=fun s=>f (p s))
          (mf.comp mp) (fun x=>bf (p x))).add (physIntegrable_unit _ (w:=fun s=>g (q s))
          (mg.comp mq) (fun x=>bg (q x)))),
        map_integrable_unit mp η mf bf,map_integrable_unit mq η mg bg,
        ← integral_add (physIntegrable_unit _ (w:=fun s=>f (p s))
          (mf.comp mp) (fun x=>bf (p x))) (physIntegrable_unit _ (w:=fun s=>g (q s))
          (mg.comp mq) (fun x=>bg (q x)))]
    have qc : quotaWeight r c=∫ s,w s ∂η :=
      (eη _ (fun j=>physIntegrable_unit _ mw bw)).symm
    have cost : rawPriceCost μ ν a b z = (budgetLaw a).real D+(budgetLaw b).real E := by
      rw [rawPrice_cost_as_law]
      dsimp only [z]
      rw [rawUnitPrice_integral μ mf bf (show budgetLaw a≪μ from withDensity_absolutelyContinuous _ _),
        rawUnitPrice_integral ν mg bg (show budgetLaw b≪ν from withDensity_absolutelyContinuous _ _)]
      rw [show (∫ x,f x ∂budgetLaw a)=(budgetLaw a).real D by
            simp [f,integral_indicator mD],
          show (∫ y,g y ∂budgetLaw b)=(budgetLaw b).real E by
            simp [g,integral_indicator mE]]
    have massX : (∫ x,f x ∂η.map p)=(η.map p).real D := by simp [f,integral_indicator mD]
    have massY : (∫ y,g y ∂η.map q)=(η.map q).real E := by simp [g,integral_indicator mE]
    obtain ⟨_,_,supUpper⟩ := quotaSupport_attained (fun v=>obj v+quotaWeight r (fun j=>G j v))
      (oc.upperSemicontinuous.add (quotaWeight_usc G (fun j=>(Gc j).upperSemicontinuous) r hr))
    have lb := supUpper z
    dsimp only [obj] at lb
    rw [cost,qsum,massX,massY] at lb
    rw [qc]
    linarith [hd hi]
  · intro v hv
    have h := hmax v ((eq v).2 hv)
    dsimp [obj] at h
    linarith

#print axioms physical_unit_marginal_price

theorem budget_as_rnDeriv {μ ρ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (a : PositiveBudget μ) (ha : ρ≪μ) :
    ρ≤budgetLaw a ↔ ∀ᵐ x∂μ,(ρ.rnDeriv μ x).toReal≤a.1 x := by
  constructor
  · intro h
    have ia : Integrable (fun x=>(ρ.rnDeriv μ x).toReal) μ := by
      simpa only [mul_one] using (integrable_toReal_rnDeriv_mul_iff ha (f:=fun _=>(1:ℝ))).2
        (integrable_const _)
    apply ae_le_of_forall_setIntegral_le ia a.2.2.1
    intro D mD _
    have e1 : (∫ x in D,(ρ.rnDeriv μ x).toReal ∂μ)=ρ.real D := by
      simpa only [mul_one,integral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
        smul_eq_mul,Measure.real] using (setIntegral_toReal_rnDeriv_mul ha (f:=fun _=>(1:ℝ)) mD)
    have e2 : (∫ x in D,a.1 x ∂μ)=(budgetLaw a).real D := by
      rw [Measure.real,budgetLaw,withDensity_apply _ mD,
        ← ofReal_integral_eq_lintegral_ofReal a.2.2.1.integrableOn (Eventually.of_forall a.2.2.2),
        ENNReal.toReal_ofReal (integral_nonneg a.2.2.2)]
    rw [e1,e2]
    exact measureReal_mono_of_le h D
  · intro h
    rw [← Measure.withDensity_rnDeriv_eq ρ μ ha,budgetLaw]
    apply withDensity_mono
    filter_upwards [h,Measure.rnDeriv_lt_top ρ μ] with x hx xf
    exact (ENNReal.ofReal_toReal xf.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hx)

def physicalPriceCost {μ : Measure X} {ν : Measure Y}
    (a : PositiveBudget μ) (b : PositiveBudget ν) (f : X→ℝ) (g : Y→ℝ) : ℝ :=
  (∫ x,f x*a.1 x ∂μ)+(∫ y,g y*b.1 y ∂ν)

def physicalPricePair {p : S→X} {q : S→Y} {μ : Measure X} {ν : Measure Y}
    (H : SolidMarginalCone p q μ ν) (w : S→ℝ) (W : ℝ) (f : X→ℝ) (g : Y→ℝ) : Prop :=
  Measurable f ∧ Measurable g ∧ (∀ x,0≤f x ∧ f x≤W) ∧ (∀ y,0≤g y ∧ g y≤W) ∧
    physicalCover H w f g

/-- Exact value/minimum part, with no regularity restriction on any
of the three measurable spaces. -/
theorem printed_marginal_price_value
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : SolidMarginalCone p q μ ν) (a : PositiveBudget μ) (b : PositiveBudget ν)
    {w : S→ℝ} {W : ℝ} (hW : 0≤W) (mw : Measurable w) (bw : ∀ s,0≤w s ∧ w s≤W) :
    ∃ f g, physicalPricePair H w W f g ∧
      IsLUB (feasibleConeScores H w a b) (physicalPriceCost a b f g) ∧
      ∀ f' g',physicalPricePair H w W f' g'→physicalPriceCost a b f g≤physicalPriceCost a b f' g' := by
  classical
  rcases eq_or_lt_of_le hW with rfl | Wp
  · have e : w=0 := funext fun s=>le_antisymm (bw s).2 (bw s).1
    subst w
    refine ⟨0,0,⟨measurable_zero,measurable_zero,fun _=>⟨le_rfl,le_rfl⟩,fun _=>⟨le_rfl,le_rfl⟩,
      fun _ _=>Eventually.of_forall (fun s=>by simp)⟩,?_⟩
    have ee : feasibleConeScores H 0 a b={0} := by
      ext z
      change (∃ η∈H.laws,η.map p≤budgetLaw a ∧ η.map q≤budgetLaw b ∧ z=∫ _s : S,(0:ℝ) ∂η) ↔ z=0
      simp only [integral_zero]
      exact ⟨fun ⟨_,_,_,_,hz⟩=>hz,fun hz=>⟨0,H.zero_mem,by simpa only [Measure.map_zero] using (show (0:Measure X)≤budgetLaw a from fun _=>by simp),
        by simpa only [Measure.map_zero] using (show (0:Measure Y)≤budgetLaw b from fun _=>by simp),hz⟩⟩
    rw [ee]
    refine ⟨by simpa only [physicalPriceCost,Pi.zero_apply,zero_mul,integral_zero,zero_add] using
      (isLUB_singleton (a:=(0:ℝ))),?_⟩
    rintro f g ⟨_,_,bf,bg,_⟩
    have ef : f=0 := funext fun x=>le_antisymm (bf x).2 (bf x).1
    have eg : g=0 := funext fun y=>le_antisymm (bg y).2 (bg y).1
    simp only [ef,eg,le_refl]
  · let w' (s : S) := w s/W
    have mw' : Measurable w' := mw.div_const _
    have bw' (s : S) : 0≤w' s ∧ w' s≤1 :=
      ⟨div_nonneg (bw s).1 Wp.le,(div_le_one Wp).2 (bw s).2⟩
    obtain ⟨u,hu,hval,hmin⟩ := physical_unit_marginal_price mp mq H a b mw' bw'
    let f (x : X) := W*rawPriceDensity μ u.1 x
    let g (y : Y) := W*rawPriceDensity ν u.2 y
    have bf (x : X) : 0≤f x ∧ f x≤W :=
      ⟨mul_nonneg Wp.le (rawPriceDensity_bound μ u.1 x).1,
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left (rawPriceDensity_bound μ u.1 x).2 Wp.le⟩
    have bg (y : Y) : 0≤g y ∧ g y≤W :=
      ⟨mul_nonneg Wp.le (rawPriceDensity_bound ν u.2 y).1,
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left (rawPriceDensity_bound ν u.2 y).2 Wp.le⟩
    refine ⟨f,g,⟨measurable_const.mul (measurable_rawPriceDensity μ u.1),
      measurable_const.mul (measurable_rawPriceDensity ν u.2),bf,bg,?_⟩,?_⟩
    · intro η hη
      exact (hu η hη).mono fun s h=>by
        dsimp [w'] at h
        rw [div_le_iff₀ Wp] at h
        dsimp [f,g]
        linarith
    have cv : physicalPriceCost a b f g=W*rawPriceCost μ ν a b u := by
      simp only [physicalPriceCost,f,g,mul_assoc,integral_const_mul,rawPriceCost,
        rawPriceDensity_budget,mul_add]
    have sc : feasibleConeScores H w a b=(fun z=>W*z) '' feasibleConeScores H w' a b := by
      have hi (η : Measure S) : (∫ s,w s ∂η)=W*(∫ s,w' s ∂η) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun s=>by dsimp [w']; field_simp
      ext z
      constructor
      · rintro ⟨η,hη,ha,hb,rfl⟩
        exact ⟨∫ s,w' s ∂η,⟨η,hη,ha,hb,rfl⟩,(hi η).symm⟩
      · rintro ⟨z,⟨η,hη,ha,hb,rfl⟩,rfl⟩
        exact ⟨η,hη,ha,hb,(hi η).symm⟩
    refine ⟨?_,?_⟩
    · rw [sc,cv]
      constructor
      · rintro _ ⟨v,hv,rfl⟩
        exact mul_le_mul_of_nonneg_left (hval.1 hv) Wp.le
      · intro d hd
        have h : d/W∈upperBounds (feasibleConeScores H w' a b) := by
          intro y hy
          apply (le_div_iff₀ Wp).2
          simpa only [mul_comm y W] using hd ⟨y,hy,rfl⟩
        rw [mul_comm W]
        exact (le_div_iff₀ Wp).1 (hval.2 h)
    · rintro f' g' ⟨mf,mg,bf',bg',hc⟩
      let F (x : X) := f' x/W
      let G (y : Y) := g' y/W
      have mF : Measurable F := mf.div_const _
      have mG : Measurable G := mg.div_const _
      have bF (x : X) : 0≤F x ∧ F x≤1 :=
        ⟨div_nonneg (bf' x).1 Wp.le,(div_le_one Wp).2 (bf' x).2⟩
      have bG (y : Y) : 0≤G y ∧ G y≤1 :=
        ⟨div_nonneg (bg' y).1 Wp.le,(div_le_one Wp).2 (bg' y).2⟩
      let z := (rawUnitPrice μ F bF,rawUnitPrice ν G bG)
      have hz : z∈feasibleUnitPrices H w' := by
        intro η hη
        have ap : rawPriceDensity μ z.1=ᵐ[η.map p] F :=
          (H.first_ac η hη).ae_le (rawUnitPrice_ae μ mF bF)
        have aq : rawPriceDensity ν z.2=ᵐ[η.map q] G :=
          (H.second_ac η hη).ae_le (rawUnitPrice_ae ν mG bG)
        filter_upwards [hc η hη,ae_of_ae_map mp.aemeasurable ap,ae_of_ae_map mq.aemeasurable aq] with s hs hp hq
        rw [hp,hq]
        dsimp [w',F,G]
        rw [← add_div]
        exact div_le_div_of_nonneg_right hs Wp.le
      rw [cv]
      refine (mul_le_mul_of_nonneg_left (hmin z hz) Wp.le).trans_eq ?_
      rw [rawPrice_cost_as_law]
      dsimp only [z]
      rw [rawUnitPrice_integral μ mF bF (show budgetLaw a≪μ from withDensity_absolutelyContinuous _ _),
        rawUnitPrice_integral ν mG bG (show budgetLaw b≪ν from withDensity_absolutelyContinuous _ _),
        integral_budgetLaw,integral_budgetLaw,mul_add,← integral_const_mul,← integral_const_mul]
      unfold physicalPriceCost
      congr 1 <;> apply integral_congr_ae
      · exact Eventually.of_forall fun x=>by dsimp [F]; field_simp
      · exact Eventually.of_forall fun y=>by dsimp [G]; field_simp

#print axioms printed_marginal_price_value

open InvariantsUniversality.Transport.JointOptimalLaws (finiteTrace finiteTrace_measurable finiteTrace_determines)
open InvariantsUniversality.Transport.Transfer (exists_measurable_lexChoice)
open InvariantsUniversality.Transport.SharpRepair (physical_kernel_acceptance)
open ProbabilityTheory

/-- Compact physical readout determined by countably many original events. -/
def rawBoxCode [MeasurableSpace.CountablyGenerated X] (μ : Measure X) [IsFiniteMeasure μ]
    (u : DominatedRawRow μ) (n : ℕ) : ℝ :=
  (u.law μ).real (finiteTrace ((Encodable.decode (α:=Finset ℕ) n).getD ∅))

theorem rawBoxCode_continuous [MeasurableSpace.CountablyGenerated X] (μ : Measure X)
    [IsFiniteMeasure μ] (n : ℕ) : Continuous (fun u : DominatedRawRow μ=>rawBoxCode μ u n) :=
  DominatedRawRow.continuous_event_real μ ⟨_,finiteTrace_measurable _⟩

theorem rawBoxCode_injective [MeasurableSpace.CountablyGenerated X] (μ : Measure X)
    [IsFiniteMeasure μ] : Injective (rawBoxCode μ) := by
  intro u v e
  apply DominatedRawRow.law_injective μ
  apply finiteTrace_determines
  intro f
  have H := congrFun e (Encodable.encode f)
  simp only [rawBoxCode,Encodable.encodek,Option.getD_some] at H
  have h := congrArg ENNReal.ofReal H
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

theorem compact_price_selector {P K : Type*} [MeasurableSpace P] [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K]
    (code : K→ℕ→ℝ) (cc : ∀ n,Continuous (fun k=>code k n)) (ic : Injective code)
    (C : P→K→ℝ) (sc : ∀ p,Continuous (C p)) (mc : ∀ k,Measurable (fun p=>C p k)) :
    ∃ F : P→K,Measurable F ∧ ∀ p k,C p (F p)≤C p k := by
  classical
  let _ := ((continuous_pi cc).isClosedEmbedding ic).isEmbedding.secondCountableTopology
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq K
  let v (p : P) := ⨅ n : ℕ,C p (d n)
  have hmn (p : P) : ∃ k : K,C p k=v p ∧ ∀ k',C p k≤C p k' := by
    obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α:=K)) (sc p).continuousOn
    have h (k' : K) := hk (Set.mem_univ k')
    have hb : BddBelow (Set.range (fun n=>C p (d n))) := ⟨C p k,by rintro _ ⟨n,rfl⟩; exact h _⟩
    refine ⟨k,le_antisymm (le_ciInf fun n=>h _) ?_,h⟩
    have hs : IsClosed {x : K | v p≤C p x} := isClosed_le continuous_const (sc p)
    have hc : Set.range d⊆{x : K | v p≤C p x} := by
      rintro _ ⟨n,rfl⟩
      exact ciInf_le hb n
    exact (hs.closure_subset_iff.2 hc) (hd k)
  have mv : Measurable v := by
    unfold v
    exact Measurable.iInf fun n=>mc (d n)
  let z (_n : ℕ) (p : P) (k : K) := C p k-v p
  have cl (n : ℕ) (p : P) : Continuous (z n p) := (sc p).sub continuous_const
  have ml (n : ℕ) (k : K) : Measurable (fun p=>z n p k) := (mc k).sub mv
  have ne (p : P) : (InvariantsUniversality.Transport.Transfer.zeros z p).Nonempty := by
    obtain ⟨k,hk,_⟩ := hmn p
    exact ⟨k,fun _=>sub_eq_zero.mpr hk⟩
  obtain ⟨F,mF,hF⟩ := exists_measurable_lexChoice d hd z (fun n k=>code k n) cl ml cc ic ne
  refine ⟨F,mF,fun p k=>?_⟩
  obtain ⟨x,hx,hmin⟩ := hmn p
  have e := sub_eq_zero.mp ((hF p).1 0)
  exact e.trans_le (hx ▸ hmin k)

theorem selected_rawBox_density {P : Type*} [MeasurableSpace P]
    [MeasurableSpace.CountablyGenerated X] (μ : Measure X) [IsFiniteMeasure μ]
    (U : P→DominatedRawRow μ)
    (mU : ∀ D,MeasurableSet D→Measurable (fun p=>((U p).law μ) D)) :
    ∃ f : P×X→ℝ,Measurable f ∧ (∀ p x,0≤f (p,x) ∧ f (p,x)≤1) ∧
      ∀ p,(fun x=>f (p,x))=ᵐ[μ] rawPriceDensity μ (U p) := by
  let κ : Kernel P X := ⟨fun _=>μ,measurable_const⟩
  let η : Kernel P X := ⟨fun p=>(U p).law μ,Measure.measurable_of_measurable_coe _ mU⟩
  let _ : IsFiniteKernel κ := ⟨μ univ,measure_lt_top _ _,fun _=>le_rfl⟩
  have h : η≤κ := fun p=>(U p).law_le μ
  let _ : IsFiniteKernel η := isFiniteKernel_of_le h
  obtain ⟨F,mF,bF,eF⟩ := physical_kernel_acceptance κ η h
  refine ⟨fun z=>(F z).toReal,mF.ennreal_toReal,fun p x=>⟨ENNReal.toReal_nonneg,?_⟩,?_⟩
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (bF p x)
  · intro p
    have er : μ.withDensity (fun x=>F (p,x))=(U p).law μ := eF p
    have h := Measure.rnDeriv_withDensity μ (mF.comp (measurable_const.prodMk measurable_id) (f:=fun x=>(p,x)))
    change (μ.withDensity (fun x=>F (p,x))).rnDeriv μ=ᵐ[μ] fun x=>F (p,x) at h
    rw [er] at h
    have hh : (fun x=>(F (p,x)).toReal)=ᵐ[μ] fun x=>(((U p).law μ).rnDeriv μ x).toReal :=
      h.symm.mono fun _ hx=>congrArg ENNReal.toReal hx
    exact hh.trans (rawPriceDensity_ae μ (U p)).symm

#print axioms compact_price_selector
#print axioms selected_rawBox_density

open scoped MeasureTheory

/-- Norm topology of the positive L¹ cone, not an input sample topology. -/
def NormPositiveBudget (μ : Measure X) := {a : Lp ℝ 1 μ // ∀ᵐ x∂μ,0≤a x}

instance (μ : Measure X) : TopologicalSpace (NormPositiveBudget μ) :=
  inferInstanceAs (TopologicalSpace {a : Lp ℝ 1 μ // ∀ᵐ x∂μ,0≤a x})

instance (μ : Measure X) : MeasurableSpace (NormPositiveBudget μ) := borel _

instance (μ : Measure X) : BorelSpace (NormPositiveBudget μ) := ⟨rfl⟩

def NormPositiveBudget.rep {μ : Measure X} (a : NormPositiveBudget μ) : PositiveBudget μ := by
  let t := (Lp.aestronglyMeasurable a.1).mk (a.1 : X→ℝ)
  let f (x : X) := max 0 (t x)
  have mf : Measurable f := measurable_const.max (Lp.aestronglyMeasurable a.1).measurable_mk
  have ef : f=ᵐ[μ] a.1 := by
    filter_upwards [(Lp.aestronglyMeasurable a.1).ae_eq_mk,a.2] with x hx hn
    change max 0 (t x)=a.1 x
    exact (congrArg (max 0) hx.symm).trans (max_eq_right hn)
  exact ⟨f,mf,((memLp_one_iff_integrable.1 (Lp.memLp a.1)).congr ef.symm),fun _=>le_max_left _ _⟩

theorem NormPositiveBudget.rep_ae {μ : Measure X} (a : NormPositiveBudget μ) :
    a.rep.1=ᵐ[μ] a.1 := by
  filter_upwards [(Lp.aestronglyMeasurable a.1).ae_eq_mk,a.2] with x hx hn
  change max 0 (((Lp.aestronglyMeasurable a.1).mk (a.1 : X→ℝ)) x)=a.1 x
  rw [← hx,max_eq_right hn]

theorem integrate_bounded_against_L1 {μ : Measure X} {f : X→ℝ}
    (mf : Measurable f) (bf : ∀ x,0≤f x ∧ f x≤1) :
    Continuous (fun a : Lp ℝ 1 μ=>∫ x,f x*a x ∂μ) := by
  have ia (a : Lp ℝ 1 μ) : Integrable (fun x=>f x*a x) μ := by
    apply (memLp_one_iff_integrable.1 (Lp.memLp a)).norm.mono'
      (mf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable a))
    exact Eventually.of_forall fun x=>by
      change ‖f x*a x‖≤‖a x‖
      rw [norm_mul,Real.norm_eq_abs (f x),abs_of_nonneg (bf x).1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (bf x).2 (norm_nonneg (a x))
  apply (show LipschitzWith 1 (fun a : Lp ℝ 1 μ=>∫ x,f x*a x ∂μ) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  rw [← integral_sub (ia a) (ia b),L1.norm_eq_integral_norm]
  have hs : (∫ x,f x*a x-f x*b x ∂μ)=(∫ x,f x*(a-b) x ∂μ) := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub a b] with x hx
    rw [hx]
    exact (mul_sub _ _ _).symm
  rw [hs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (ia (a-b)).norm (memLp_one_iff_integrable.1 (Lp.memLp (a-b))).norm
  intro x
  change ‖f x*(a-b) x‖≤‖(a-b) x‖
  rw [norm_mul,Real.norm_eq_abs (f x),abs_of_nonneg (bf x).1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (bf x).2 (norm_nonneg _)

theorem continuous_normBudget_cost {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (u : DominatedRawRow μ×DominatedRawRow ν) :
    Continuous (fun p : NormPositiveBudget μ×NormPositiveBudget ν=>
      rawPriceCost μ ν p.1.rep p.2.rep u) := by
  rw [show (fun p : NormPositiveBudget μ×NormPositiveBudget ν=>
      rawPriceCost μ ν p.1.rep p.2.rep u)=fun p=>
      (∫ x,rawPriceDensity μ u.1 x*p.1.1 x ∂μ)+(∫ y,rawPriceDensity ν u.2 y*p.2.1 y ∂ν) by
    funext p
    simp only [rawPriceCost,← rawPriceDensity_budget]
    congr 1 <;> apply integral_congr_ae
    · exact p.1.rep_ae.mono fun x hx=>congrArg (fun r=>rawPriceDensity μ u.1 x*r) hx
    · exact p.2.rep_ae.mono fun y hy=>congrArg (fun r=>rawPriceDensity ν u.2 y*r) hy]
  exact ((integrate_bounded_against_L1 (μ:=μ) (measurable_rawPriceDensity μ u.1)
    (rawPriceDensity_bound μ u.1)).comp (continuous_subtype_val.comp continuous_fst)).add
      ((integrate_bounded_against_L1 (μ:=ν) (measurable_rawPriceDensity ν u.2)
        (rawPriceDensity_bound ν u.2)).comp (continuous_subtype_val.comp continuous_snd))

theorem standardBorel_unit_marginal_prices
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : SolidMarginalCone p q μ ν) {w : S→ℝ} (mw : Measurable w)
    (bw : ∀ s,0≤w s ∧ w s≤1) :
    ∃ (F : (NormPositiveBudget μ×NormPositiveBudget ν)×X→ℝ)
      (G : (NormPositiveBudget μ×NormPositiveBudget ν)×Y→ℝ),Measurable F ∧ Measurable G ∧
      ∀ ab,physicalPricePair H w 1 (fun x=>F (ab,x)) (fun y=>G (ab,y)) ∧
        IsLUB (feasibleConeScores H w ab.1.rep ab.2.rep)
          (physicalPriceCost ab.1.rep ab.2.rep (fun x=>F (ab,x)) (fun y=>G (ab,y))) := by
  classical
  let K := ↥(feasibleUnitPrices H w)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (feasibleUnitPrices_closed mp mq H mw bw).isCompact
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  have ne : Nonempty K := by
    let z (ρ : Measure X) : PositiveBudget ρ :=
      ⟨0,measurable_zero,integrable_zero _ _ _,fun _=>le_rfl⟩
    let z' (ρ : Measure Y) : PositiveBudget ρ :=
      ⟨0,measurable_zero,integrable_zero _ _ _,fun _=>le_rfl⟩
    obtain ⟨u,hu,_⟩ := physical_unit_marginal_price mp mq H (z μ) (z' ν) mw bw
    exact ⟨⟨u,hu⟩⟩
  let _ : Nonempty K := ne
  let c (u : K) (n : ℕ) : ℝ :=
    if n%2=0 then rawBoxCode μ u.1.1 (n/2) else rawBoxCode ν u.1.2 (n/2)
  have cc (n : ℕ) : Continuous (fun u=>c u n) := by
    classical
    by_cases h : n%2=0
    · have e : (fun u : K=>c u n)=(fun u : K=>rawBoxCode μ u.1.1 (n/2)) := by
        funext u
        simp [c,h]
      rw [e]
      exact (rawBoxCode_continuous μ (n/2)).comp (continuous_fst.comp continuous_subtype_val)
    · have e : (fun u : K=>c u n)=(fun u : K=>rawBoxCode ν u.1.2 (n/2)) := by
        funext u
        simp [c,h]
      rw [e]
      exact (rawBoxCode_continuous ν (n/2)).comp (continuous_snd.comp continuous_subtype_val)
  have ic : Injective c := by
    intro u v h
    apply Subtype.ext
    apply Prod.ext
    · apply rawBoxCode_injective μ
      funext n
      have e := congrFun h (2*n)
      simpa [c] using e
    · apply rawBoxCode_injective ν
      funext n
      have e := congrFun h (2*n+1)
      have em : (2*n+1)%2=1 := by omega
      have ed : (2*n+1)/2=n := by omega
      simpa only [c,em,ed,one_ne_zero,ite_false] using e
  let C (ab : NormPositiveBudget μ×NormPositiveBudget ν) (u : K) :=
    rawPriceCost μ ν ab.1.rep ab.2.rep u.1
  have sc (ab : NormPositiveBudget μ×NormPositiveBudget ν) : Continuous (C ab) :=
    (((continuous_rawPrice_moment μ _ ab.1.rep.2.1 ab.1.rep.2.2.1 ab.1.rep.2.2.2).comp
      (continuous_fst.comp continuous_subtype_val)).add
      ((continuous_rawPrice_moment ν _ ab.2.rep.2.1 ab.2.rep.2.2.1 ab.2.rep.2.2.2).comp
        (continuous_snd.comp continuous_subtype_val)))
  have mc (u : K) : Measurable (fun ab=>C ab u) := by
    have e (ab : NormPositiveBudget μ×NormPositiveBudget ν) :
        C ab u=(∫ x,rawPriceDensity μ u.1.1 x*ab.1.1 x ∂μ)+
          (∫ y,rawPriceDensity ν u.1.2 y*ab.2.1 y ∂ν) := by
      simp only [C,rawPriceCost,← rawPriceDensity_budget]
      congr 1 <;> apply integral_congr_ae
      · exact ab.1.rep_ae.mono fun x hx=>congrArg (fun r=>rawPriceDensity μ u.1.1 x*r) hx
      · exact ab.2.rep_ae.mono fun y hy=>congrArg (fun r=>rawPriceDensity ν u.1.2 y*r) hy
    simp only [e]
    have cμ : Continuous (fun a : NormPositiveBudget μ=>∫ x,rawPriceDensity μ u.1.1 x*a.1 x ∂μ) :=
      (integrate_bounded_against_L1 (μ:=μ) (measurable_rawPriceDensity μ u.1.1)
        (rawPriceDensity_bound μ u.1.1)).comp continuous_subtype_val
    have cν : Continuous (fun b : NormPositiveBudget ν=>∫ y,rawPriceDensity ν u.1.2 y*b.1 y ∂ν) :=
      (integrate_bounded_against_L1 (μ:=ν) (measurable_rawPriceDensity ν u.1.2)
        (rawPriceDensity_bound ν u.1.2)).comp continuous_subtype_val
    have mμ : Measurable (fun a : NormPositiveBudget μ=>∫ x,rawPriceDensity μ u.1.1 x*a.1 x ∂μ) := cμ.measurable
    have mν : Measurable (fun b : NormPositiveBudget ν=>∫ y,rawPriceDensity ν u.1.2 y*b.1 y ∂ν) := cν.measurable
    exact (mμ.comp measurable_fst).add (mν.comp measurable_snd)
  obtain ⟨U,mU,hU⟩ := compact_price_selector c cc ic C sc mc
  have ux (D : Set X) (mD : MeasurableSet D) :
      Measurable (fun ab=>((U ab).1.1.law μ) D) :=
    ((DominatedRawRow.continuous_event μ ⟨D,mD⟩).comp
      (continuous_fst.comp continuous_subtype_val)).measurable.comp mU
  have uy (D : Set Y) (mD : MeasurableSet D) :
      Measurable (fun ab=>((U ab).1.2.law ν) D) :=
    ((DominatedRawRow.continuous_event ν ⟨D,mD⟩).comp
      (continuous_snd.comp continuous_subtype_val)).measurable.comp mU
  obtain ⟨F,mF,bF,eF⟩ := selected_rawBox_density μ (fun ab=>(U ab).1.1) ux
  obtain ⟨G,mG,bG,eG⟩ := selected_rawBox_density ν (fun ab=>(U ab).1.2) uy
  refine ⟨F,G,mF,mG,fun ab=>?_⟩
  have cov : physicalCover H w (fun x=>F (ab,x)) (fun y=>G (ab,y)) := by
    intro η hη
    have hX := ae_of_ae_map mp.aemeasurable ((H.first_ac η hη).ae_le (eF ab))
    have hY := ae_of_ae_map mq.aemeasurable ((H.second_ac η hη).ae_le (eG ab))
    filter_upwards [(U ab).2 η hη,hX,hY] with s hs hx hy
    rwa [hx,hy]
  refine ⟨⟨mF.comp measurable_prodMk_left,mG.comp measurable_prodMk_left,bF ab,bG ab,cov⟩,?_⟩
  have ep : physicalPriceCost ab.1.rep ab.2.rep (fun x=>F (ab,x)) (fun y=>G (ab,y)) =
      C ab (U ab) := by
    simp only [physicalPriceCost,C,rawPriceCost,← rawPriceDensity_budget]
    congr 1 <;> apply integral_congr_ae
    · exact (eF ab).mono fun x hx=>congrArg (fun r=>r*ab.1.rep.1 x) hx
    · exact (eG ab).mono fun y hy=>congrArg (fun r=>r*ab.2.rep.1 y) hy
  obtain ⟨u,hu,hv,hmin⟩ := physical_unit_marginal_price mp mq H ab.1.rep ab.2.rep mw bw
  have er : C ab (U ab)=rawPriceCost μ ν ab.1.rep ab.2.rep u :=
    le_antisymm (hU ab ⟨u,hu⟩) (hmin _ (U ab).2)
  rw [ep,er]
  exact hv

#print axioms standardBorel_unit_marginal_prices

/-- Literal coupled rounding, where the two threshold tests agree on the
integer target even though neither rounded term alone dominates its source. -/
def marginalFloor (r t : ℝ) : ℝ := (⌊r+t⌋ : ℤ)
def marginalCeil (r t : ℝ) : ℝ := (⌈r-t⌉ : ℤ)

theorem measurable_marginalFloor {A : Type*} [MeasurableSpace A] {r t : A→ℝ}
    (mr : Measurable r) (mt : Measurable t) : Measurable (fun x=>marginalFloor (r x) (t x)) := by
  have m : Measurable (Int.floor : ℝ→ℤ) := measurable_to_countable fun x=>by
    rw [Int.preimage_floor_singleton]
    exact measurableSet_Ico
  exact (measurable_of_countable (f:=(Int.cast : ℤ→ℝ))).comp (m.comp (mr.add mt))

theorem measurable_marginalCeil {A : Type*} [MeasurableSpace A] {r t : A→ℝ}
    (mr : Measurable r) (mt : Measurable t) : Measurable (fun x=>marginalCeil (r x) (t x)) := by
  have m : Measurable (Int.ceil : ℝ→ℤ) := measurable_to_countable fun x=>by
    rw [Int.preimage_ceil_singleton]
    exact measurableSet_Ioc
  exact (measurable_of_countable (f:=(Int.cast : ℤ→ℝ))).comp (m.comp (mr.sub mt))

def marginalShiftLaw : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsFiniteMeasure marginalShiftLaw :=
  inferInstanceAs (IsFiniteMeasure (volume.restrict (Ico (0:ℝ) 1)))

theorem marginalShiftLaw_total : marginalShiftLaw.real univ=1 := by
  simp [marginalShiftLaw,Measure.real,Real.volume_Ico]

theorem marginalShift_average_cut {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) :
    (∫ s, (Ici t).indicator (fun _=> (1:ℝ)) s ∂marginalShiftLaw)=1-t := by
  rw [integral_indicator measurableSet_Ici,integral_const,smul_eq_mul,mul_one,
    Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have E : Ici t∩Ico (0:ℝ) 1=Ico t 1 := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,hx'.2⟩
    · intro hx
      exact ⟨hx.1,ht0.trans hx.1,hx.2⟩
  rw [marginalShiftLaw,Measure.restrict_apply measurableSet_Ici,E,
    Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]

theorem marginalFloor_step (r s : ℝ) (hs : s∈Ico (0:ℝ) 1) :
    marginalFloor r s=(⌊r⌋ : ℤ)+(Ici (((⌊r⌋ : ℤ):ℝ)+1-r)).indicator (fun _=>1) s := by
  have hb := Int.floor_le r
  have ha := Int.lt_floor_add_one r
  by_cases h : s∈Ici (((⌊r⌋ : ℤ):ℝ)+1-r)
  · have e : ⌊r+s⌋=⌊r⌋+1 := Int.floor_eq_iff.2 (by
      simp only [Int.cast_add,Int.cast_one]
      change ((⌊r⌋ : ℤ):ℝ)+1-r≤s at h
      exact ⟨by linarith,by linarith [hs.2]⟩)
    simp [marginalFloor,e,h]
  · have e : ⌊r+s⌋=⌊r⌋ := Int.floor_eq_iff.2 (by
      change ¬((⌊r⌋ : ℤ):ℝ)+1-r≤s at h
      exact ⟨by linarith [hs.1],by linarith [lt_of_not_ge h]⟩)
    simp [marginalFloor,e,h]

theorem marginalCeil_step (r s : ℝ) (hs : s∈Ico (0:ℝ) 1) :
    marginalCeil r s=(⌈r⌉ : ℤ)-(Ici (r-((⌈r⌉ : ℤ):ℝ)+1)).indicator (fun _=>1) s := by
  have hb := Int.le_ceil r
  have ha := Int.ceil_lt_add_one r
  by_cases h : s∈Ici (r-((⌈r⌉ : ℤ):ℝ)+1)
  · have e : ⌈r-s⌉=⌈r⌉-1 := Int.ceil_eq_iff.2 (by
      simp only [Int.cast_sub,Int.cast_one]
      change r-((⌈r⌉ : ℤ):ℝ)+1≤s at h
      exact ⟨by linarith [hs.2],by linarith⟩)
    simp [marginalCeil,e,h]
  · have e : ⌈r-s⌉=⌈r⌉ := Int.ceil_eq_iff.2 (by
      change ¬r-((⌈r⌉ : ℤ):ℝ)+1≤s at h
      exact ⟨by linarith [lt_of_not_ge h],by linarith [hs.1]⟩)
    simp [marginalCeil,e,h]

theorem marginalFloor_average (r : ℝ) : ∫ s,marginalFloor r s ∂marginalShiftLaw = r := by
  let t : ℝ := ((⌊r⌋ : ℤ):ℝ)+1-r
  have h0 : 0≤t := by dsimp [t]; linarith [Int.lt_floor_add_one r]
  have h1 : t≤1 := by dsimp [t]; linarith [Int.floor_le r]
  have e : (fun s=>marginalFloor r s)=ᵐ[marginalShiftLaw]
      fun s=>((⌊r⌋ : ℤ):ℝ)+(Ici t).indicator (fun _=>(1:ℝ)) s :=
    (ae_restrict_mem measurableSet_Ico).mono fun s hs=>marginalFloor_step r s hs
  rw [integral_congr_ae e,integral_add (integrable_const _)
    ((integrable_const (1:ℝ)).indicator measurableSet_Ici),
    integral_const,smul_eq_mul,marginalShiftLaw_total,one_mul,marginalShift_average_cut h0 h1]
  dsimp [t]
  ring

theorem marginalCeil_average (r : ℝ) : ∫ s,marginalCeil r s ∂marginalShiftLaw = r := by
  let t : ℝ := r-((⌈r⌉ : ℤ):ℝ)+1
  have h0 : 0≤t := by dsimp [t]; linarith [Int.ceil_lt_add_one r]
  have h1 : t≤1 := by dsimp [t]; linarith [Int.le_ceil r]
  have e : (fun s=>marginalCeil r s)=ᵐ[marginalShiftLaw]
      fun s=>((⌈r⌉ : ℤ):ℝ)-(Ici t).indicator (fun _=>(1:ℝ)) s :=
    (ae_restrict_mem measurableSet_Ico).mono fun s hs=>marginalCeil_step r s hs
  rw [integral_congr_ae e,integral_sub (integrable_const _)
    ((integrable_const (1:ℝ)).indicator measurableSet_Ici),
    integral_const,smul_eq_mul,marginalShiftLaw_total,one_mul,marginalShift_average_cut h0 h1]
  dsimp [t]
  ring

theorem marginalCoupledRound_ge {f g s : ℝ} {w : ℤ} (h : (w:ℝ)≤f+g) :
    (w:ℝ)≤marginalCeil f s+marginalFloor g s := by
  have hi : w-⌈f-s⌉≤⌊g+s⌋ := Int.le_floor.mpr (by
    push_cast
    linarith [Int.le_ceil (f-s)])
  dsimp [marginalCeil,marginalFloor]
  exact_mod_cast (by omega : w≤⌈f-s⌉+⌊g+s⌋)

theorem marginalFloor_bound {n : ℕ} {r s : ℝ} (hs : s∈Ico (0:ℝ) 1)
    (r0 : 0≤r) (rn : r≤n) :
    0≤marginalFloor r s ∧ marginalFloor r s≤n := by
  have h1 : 0≤⌊r+s⌋ := Int.floor_nonneg.mpr (add_nonneg r0 hs.1)
  have h2 : ⌊r+s⌋<(n:ℤ)+1 := Int.floor_lt.mpr (by push_cast; linarith [hs.2])
  unfold marginalFloor
  exact ⟨by exact_mod_cast h1,by exact_mod_cast (by omega : ⌊r+s⌋≤(n:ℤ))⟩

theorem marginalCeil_bound {n : ℕ} {r s : ℝ} (hs : s∈Ico (0:ℝ) 1)
    (r0 : 0≤r) (rn : r≤n) :
    0≤marginalCeil r s ∧ marginalCeil r s≤n := by
  have h1 : 0≤⌈r-s⌉ := Int.ceil_nonneg_of_neg_one_lt (by linarith [hs.2])
  have h2 : ⌈r-s⌉≤(n:ℤ) := Int.ceil_le.mpr (by push_cast; linarith [hs.1])
  unfold marginalCeil
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

#print axioms marginalFloor_average
#print axioms marginalCeil_average
#print axioms marginalCoupledRound_ge

def marginalShiftClamp (s : ℝ) := if s∈Ico (0:ℝ) 1 then s else 0

theorem measurable_marginalShiftClamp : Measurable marginalShiftClamp :=
  measurable_id.ite measurableSet_Ico measurable_const

theorem marginalShiftClamp_mem (s : ℝ) : marginalShiftClamp s∈Ico (0:ℝ) 1 := by
  by_cases h : s∈Ico (0:ℝ) 1
  · simpa only [marginalShiftClamp,ite_eq_left h] using h
  · simp [marginalShiftClamp,h]

theorem shifted_price_average (ρ : Measure X) [IsFiniteMeasure ρ]
    {f : X→ℝ} (mf : Measurable f) {N : ℕ} (bf : ∀ x,0≤f x ∧ f x≤N)
    (R : ℝ→ℝ→ℝ)
    (mR : Measurable (fun z : ℝ×ℝ=>R z.1 z.2))
    (bR : ∀ r s : ℝ, s∈Ico (0:ℝ) 1 → 0≤r → r≤N → 0≤R r s ∧ R r s≤N)
    (aR : ∀ r, (∫ s,R r s ∂marginalShiftLaw)=r) :
    Measurable (fun s=>∫ x,R (f x) (marginalShiftClamp s) ∂ρ) ∧
      Integrable (fun s=>∫ x,R (f x) (marginalShiftClamp s) ∂ρ) marginalShiftLaw ∧
      (∫ s, (∫ x,R (f x) (marginalShiftClamp s) ∂ρ) ∂marginalShiftLaw)=∫ x,f x ∂ρ := by
  let R' (s : ℝ) (x : X) := R (f x) (marginalShiftClamp s)
  have m : Measurable (Function.uncurry R') :=
    mR.comp ((mf.comp measurable_snd).prodMk (measurable_marginalShiftClamp.comp measurable_fst))
  have ii : Integrable (Function.uncurry R') (marginalShiftLaw.prod ρ) := by
    apply Integrable.of_bound m.aestronglyMeasurable (N:ℝ)
    exact Eventually.of_forall fun ⟨s,x⟩=>by
      change ‖R (f x) (marginalShiftClamp s)‖≤N
      obtain ⟨h0,h1⟩ := bR (f x) _ (marginalShiftClamp_mem s) (bf x).1 (bf x).2
      simpa only [Real.norm_eq_abs,abs_of_nonneg h0] using h1
  refine ⟨m.stronglyMeasurable.integral_prod_right.measurable,ii.integral_prod_left,?_⟩
  rw [integral_integral_swap ii]
  apply integral_congr_ae
  refine Eventually.of_forall fun x=>(integral_congr_ae ?_).trans (aR (f x))
  exact (ae_restrict_mem measurableSet_Ico).mono fun s hs=>by dsimp only [R',marginalShiftClamp]; rw [ite_eq_left hs]

theorem marginal_floor_eventually_zero (r : ℝ) {s : ℕ→ℝ}
    (hs : ∀ n,s n∈Ico (0:ℝ) 1) (ht : Tendsto s atTop (𝓝 0)) :
    ∀ᶠ n in atTop, marginalFloor r (s n)=marginalFloor r 0 := by
  have h0 : 0<((⌊r⌋:ℤ):ℝ)+1-r := by linarith [Int.lt_floor_add_one r]
  filter_upwards [ht.eventually (gt_mem_nhds h0)] with n hn
  rw [marginalFloor_step r (s n) (hs n)]
  have no : s n∉Ici (((⌊r⌋:ℤ):ℝ)+1-r) := not_le.mpr hn
  simp [no,marginalFloor]

theorem marginal_ceil_eventually_zero (r : ℝ) {s : ℕ→ℝ}
    (hs : ∀ n,s n∈Ico (0:ℝ) 1) (ht : Tendsto s atTop (𝓝 0)) :
    ∀ᶠ n in atTop, marginalCeil r (s n)=marginalCeil r 0 := by
  have h0 : 0<r-((⌈r⌉:ℤ):ℝ)+1 := by linarith [Int.ceil_lt_add_one r]
  filter_upwards [ht.eventually (gt_mem_nhds h0)] with n hn
  rw [marginalCeil_step r (s n) (hs n)]
  have no : s n∉Ici (r-((⌈r⌉:ℤ):ℝ)+1) := not_le.mpr hn
  simp [no,marginalCeil]

/-- Given an exact minimum, the fixed deterministic orientation at zero
preserves it. This is usable unchanged by the Borel parameter route. -/
theorem integer_marginal_round_zero
    {p : S→X} {q : S→Y} {μ : Measure X} {ν : Measure Y}
    (H : SolidMarginalCone p q μ ν) (a : PositiveBudget μ) (b : PositiveBudget ν)
    {w : S→ℝ} {N : ℕ} (integerScore : ∀ s,∃ i : ℤ,w s=i)
    {f : X→ℝ} {g : Y→ℝ} (hf : physicalPricePair H w N f g)
    (optimal : ∀ f' g',physicalPricePair H w N f' g'→physicalPriceCost a b f g≤physicalPriceCost a b f' g') :
    physicalPricePair H w N (fun x=>marginalCeil (f x) 0) (fun y=>marginalFloor (g y) 0) ∧
      physicalPriceCost a b (fun x=>marginalCeil (f x) 0) (fun y=>marginalFloor (g y) 0)=
        physicalPriceCost a b f g := by
  classical
  obtain ⟨mf,mg,bf,bg,cov⟩ := hf
  have cover (s : ℝ) (hs : s∈Ico (0:ℝ) 1) :
      physicalPricePair H w N (fun x=>marginalCeil (f x) s) (fun y=>marginalFloor (g y) s) := by
    refine ⟨measurable_marginalCeil mf measurable_const,measurable_marginalFloor mg measurable_const,
      fun x=>marginalCeil_bound hs (bf x).1 (bf x).2,fun y=>marginalFloor_bound hs (bg y).1 (bg y).2,?_⟩
    intro η hη
    filter_upwards [cov η hη] with x hx
    obtain ⟨i,hi⟩ := integerScore x
    rw [hi] at hx ⊢
    exact marginalCoupledRound_ge hx
  let C (s : ℝ) :=
    (∫ x,marginalCeil (f x) (marginalShiftClamp s) ∂budgetLaw a)+
      (∫ y,marginalFloor (g y) (marginalShiftClamp s) ∂budgetLaw b)
  let v := physicalPriceCost a b f g
  obtain ⟨_,i1,e1⟩ := shifted_price_average (budgetLaw a) mf bf marginalCeil
    (measurable_marginalCeil measurable_fst measurable_snd) (fun _ _=>marginalCeil_bound) marginalCeil_average
  obtain ⟨_,i2,e2⟩ := shifted_price_average (budgetLaw b) mg bg marginalFloor
    (measurable_marginalFloor measurable_fst measurable_snd) (fun _ _=>marginalFloor_bound) marginalFloor_average
  have lv (s : ℝ) : v≤C s := by
    simp only [C,integral_budgetLaw]
    exact optimal _ _ (cover _ (marginalShiftClamp_mem s))
  have aeq : ∀ᵐ s∂marginalShiftLaw,C s=v := by
    have e : (∫ s,C s-v ∂marginalShiftLaw)=0 := by
      have iC : Integrable C marginalShiftLaw := i1.add i2
      have t1 : (∫ s,C s-v ∂marginalShiftLaw)=
          (∫ s,C s ∂marginalShiftLaw)-(∫ _s : ℝ,v ∂marginalShiftLaw) :=
        integral_sub iC (integrable_const v)
      have t2 : (∫ s,C s ∂marginalShiftLaw)=
          (∫ s, (∫ x,marginalCeil (f x) (marginalShiftClamp s) ∂budgetLaw a) ∂marginalShiftLaw)+
          (∫ s, (∫ y,marginalFloor (g y) (marginalShiftClamp s) ∂budgetLaw b) ∂marginalShiftLaw) :=
        integral_add i1 i2
      rw [t1,t2,e1,e2]
      simp only [v,physicalPriceCost,integral_budgetLaw,integral_const,smul_eq_mul,
        marginalShiftLaw_total,one_mul,sub_self]
    have ae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun s=>sub_nonneg.mpr (lv s))
      ((i1.add i2).sub (integrable_const v))).1 e
    exact ae0.mono fun _ h=>sub_eq_zero.mp h
  have hs (n : ℕ) : ∃ s∈Ioo (0:ℝ) (1/((n:ℝ)+2)), C s=v := by
    let D := Ioo (0:ℝ) (1/((n:ℝ)+2))
    have hpos : 0<1/((n:ℝ)+2) := by positivity
    have hle : 1/((n:ℝ)+2)≤1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have sub : D⊆Ico (0:ℝ) 1 := fun _ hs=>⟨hs.1.le,hs.2.trans_le hle⟩
    by_contra! h
    have en : marginalShiftLaw D=0 := by
      have e : ∀ᵐ s∂marginalShiftLaw,s∉D :=
        aeq.mono fun s hC hD=>h s hD hC
      simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp e
    have ep : marginalShiftLaw D≠0 := by
      rw [marginalShiftLaw,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr sub,
        Real.volume_Ioo,sub_zero,ENNReal.ofReal_ne_zero_iff]
      exact hpos
    exact ep en
  choose s sm se using hs
  have sb (n : ℕ) : s n∈Ico (0:ℝ) 1 :=
    ⟨(sm n).1.le,(sm n).2.trans_le ((div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n]))⟩
  have st : Tendsto s atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n=>(sm n).1.le) (fun n=>(sm n).2.le)
    have h : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have e : (fun n : ℕ=>1/((n:ℝ)+2))=((fun r : ℝ=>r⁻¹) ∘ (fun n : ℕ=>(n:ℝ)+2)) :=
      funext fun n=>one_div _
    rw [e]
    exact tendsto_inv_atTop_zero.comp h
  have lf : Tendsto (fun n=>∫ x,marginalCeil (f x) (s n) ∂budgetLaw a) atTop
      (𝓝 (∫ x,marginalCeil (f x) 0 ∂budgetLaw a)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>(N:ℝ))
      (fun _=>(measurable_marginalCeil mf measurable_const).aestronglyMeasurable) (integrable_const _)
    · intro n
      exact Eventually.of_forall fun x=>by
        obtain ⟨h0,h1⟩ := marginalCeil_bound (sb n) (bf x).1 (bf x).2
        simpa only [Real.norm_eq_abs,abs_of_nonneg h0] using h1
    · exact Eventually.of_forall fun x=>tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (marginal_ceil_eventually_zero (f x) sb st))
  have lg : Tendsto (fun n=>∫ y,marginalFloor (g y) (s n) ∂budgetLaw b) atTop
      (𝓝 (∫ y,marginalFloor (g y) 0 ∂budgetLaw b)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>(N:ℝ))
      (fun _=>(measurable_marginalFloor mg measurable_const).aestronglyMeasurable) (integrable_const _)
    · intro n
      exact Eventually.of_forall fun y=>by
        obtain ⟨h0,h1⟩ := marginalFloor_bound (sb n) (bg y).1 (bg y).2
        simpa only [Real.norm_eq_abs,abs_of_nonneg h0] using h1
    · exact Eventually.of_forall fun y=>tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (marginal_floor_eventually_zero (g y) sb st))
  have leq (n : ℕ) : C (s n)=
      (∫ x,marginalCeil (f x) (s n) ∂budgetLaw a)+(∫ y,marginalFloor (g y) (s n) ∂budgetLaw b) := by
    simp only [C,marginalShiftClamp,ite_eq_left (sb n)]
  have l : Tendsto (fun _ : ℕ=>v) atTop (𝓝 ((∫ x,marginalCeil (f x) 0 ∂budgetLaw a)+
      (∫ y,marginalFloor (g y) 0 ∂budgetLaw b))) :=
    (lf.add lg).congr fun n=>((leq n).symm.trans (se n))
  have e := tendsto_nhds_unique l tendsto_const_nhds
  refine ⟨cover 0 (by norm_num),?_⟩
  simpa only [v,physicalPriceCost,integral_budgetLaw] using e

#print axioms integer_marginal_round_zero

theorem physIntegrable_bound (ρ : Measure X) [IsFiniteMeasure ρ] {W : ℝ}
    {h : X→ℝ} (mh : Measurable h) (bh : ∀ x,0≤h x ∧ h x≤W) : Integrable h ρ :=
  Integrable.of_bound mh.aestronglyMeasurable W (Eventually.of_forall fun x=>by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (bh x).1] using (bh x).2)

theorem physicalWeakDual_bounded
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} (H : SolidMarginalCone p q μ ν)
    (a : PositiveBudget μ) (b : PositiveBudget ν)
    {w : S→ℝ} {W : ℝ} (mw : Measurable w) (bw : ∀ s,0≤w s ∧ w s≤W)
    {f : X→ℝ} {g : Y→ℝ} (hc : physicalPricePair H w W f g) :
    physicalPriceCost a b f g∈upperBounds (feasibleConeScores H w a b) := by
  rintro _ ⟨η,hη,hp,hq,rfl⟩
  let _ : IsFiniteMeasure η := H.finite_mem η hη
  obtain ⟨mf,mg,bf,bg,cov⟩ := hc
  have i1 : Integrable (fun s : S=>f (p s)) η  := physIntegrable_bound η (h:=fun s : S=>f (p s))
    (mf.comp mp) (fun s : S=>bf (p s))
  have i2 : Integrable (fun s : S=>g (q s)) η  := physIntegrable_bound η (h:=fun s : S=>g (q s))
    (mg.comp mq) (fun s : S=>bg (q s))
  have h := integral_mono_ae (physIntegrable_bound η mw bw) (i1.add i2) (cov η hη)
  simp only [Pi.add_apply] at h
  rw [integral_add i1 i2,← integral_map mp.aemeasurable (physIntegrable_bound (η.map p) mf bf).aestronglyMeasurable,
    ← integral_map mq.aemeasurable (physIntegrable_bound (η.map q) mg bg).aestronglyMeasurable] at h
  rw [physicalPriceCost,← integral_budgetLaw,← integral_budgetLaw]
  exact h.trans (add_le_add
    (integral_mono_measure hp (Eventually.of_forall fun x=>(bf x).1) (physIntegrable_bound _ mf bf))
    (integral_mono_measure hq (Eventually.of_forall fun y=>(bg y).1) (physIntegrable_bound _ mg bg)))

omit [MeasurableSpace S] in
theorem integer_score_nat_bound {w : S→ℝ} {W : ℝ} (hW : 0≤W)
    (bw : ∀ s,0≤w s ∧ w s≤W) (integerScore : ∀ s,∃ i : ℤ,w s=i) :
    ((⌊W⌋₊:ℕ):ℝ)≤W ∧ ∀ s,0≤w s ∧ w s≤(⌊W⌋₊:ℕ) := by
  refine ⟨Nat.floor_le hW,fun s=>⟨(bw s).1,?_⟩⟩
  obtain ⟨i,hi⟩ := integerScore s
  have inz : 0 ≤ i := by exact_mod_cast (show (0:ℝ) ≤ (i:ℝ) from hi ▸ (bw s).1)
  have e : (i.toNat:ℝ)=w s := by
    rw [hi]
    exact_mod_cast Int.toNat_of_nonneg inz
  rw [← e]
  have bound : (i.toNat:ℝ)≤W := by rw [e]; exact (bw s).2
  exact_mod_cast (Nat.le_floor bound : i.toNat ≤ ⌊W⌋₊)

theorem printed_marginal_price_integer
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : SolidMarginalCone p q μ ν) (a : PositiveBudget μ) (b : PositiveBudget ν)
    {w : S→ℝ} {W : ℝ} (hW : 0≤W) (mw : Measurable w) (bw : ∀ s,0≤w s ∧ w s≤W)
    (integerScore : ∀ s,∃ i : ℤ,w s=i) :
    ∃ f g, physicalPricePair H w W f g ∧ (∀ x,∃ i : ℤ,f x=i) ∧ (∀ y,∃ i : ℤ,g y=i) ∧
      IsLUB (feasibleConeScores H w a b) (physicalPriceCost a b f g) ∧
      ∀ f' g',physicalPricePair H w W f' g'→physicalPriceCost a b f g≤physicalPriceCost a b f' g' := by
  obtain ⟨nw,nb⟩ := integer_score_nat_bound hW bw integerScore
  obtain ⟨f,g,hf,hval,hmin⟩ := printed_marginal_price_value mp mq H a b
    (W:=(⌊W⌋₊:ℕ)) (Nat.cast_nonneg _) mw nb
  obtain ⟨⟨mf,mg,bf,bg,cov⟩,e⟩ := integer_marginal_round_zero H a b integerScore hf hmin
  let F (x : X) := marginalCeil (f x) 0
  let G (y : Y) := marginalFloor (g y) 0
  have he : IsLUB (feasibleConeScores H w a b) (physicalPriceCost a b F G) := by
    rw [e]
    exact hval
  refine ⟨F,G,⟨mf,mg,fun x=>⟨(bf x).1,(bf x).2.trans nw⟩,
    fun y=>⟨(bg y).1,(bg y).2.trans nw⟩,cov⟩,fun x=>⟨⌈f x-0⌉,rfl⟩,
    fun y=>⟨⌊g y+0⌋,rfl⟩,he,?_⟩
  intro f' g' hf'
  exact he.2 (physicalWeakDual_bounded mp mq H a b mw bw hf')

/-- Jointly measurable prices on the norm budget cones and the original
reference coordinates. No topology or standard-Borel assumption on S. -/
theorem printed_marginal_price_borel
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : SolidMarginalCone p q μ ν) {w : S→ℝ} {W : ℝ} (hW : 0≤W)
    (mw : Measurable w) (bw : ∀ s,0≤w s ∧ w s≤W) :
    ∃ (F : (NormPositiveBudget μ×NormPositiveBudget ν)×X→ℝ)
      (G : (NormPositiveBudget μ×NormPositiveBudget ν)×Y→ℝ),Measurable F ∧ Measurable G ∧
      ∀ ab,physicalPricePair H w W (fun x=>F (ab,x)) (fun y=>G (ab,y)) ∧
        IsLUB (feasibleConeScores H w ab.1.rep ab.2.rep)
          (physicalPriceCost ab.1.rep ab.2.rep (fun x=>F (ab,x)) (fun y=>G (ab,y))) ∧
        ∀ f' g',physicalPricePair H w W f' g'→
          physicalPriceCost ab.1.rep ab.2.rep (fun x=>F (ab,x)) (fun y=>G (ab,y))≤
          physicalPriceCost ab.1.rep ab.2.rep f' g' := by
  rcases eq_or_lt_of_le hW with rfl | Wp
  · refine ⟨0,0,measurable_zero,measurable_zero,?_⟩
    intro ab
    obtain ⟨f,g,hf,hv,hm⟩ := printed_marginal_price_value mp mq H ab.1.rep ab.2.rep hW mw bw
    have ef : f=0 := funext fun x=>le_antisymm (hf.2.2.1 x).2 (hf.2.2.1 x).1
    have eg : g=0 := funext fun y=>le_antisymm (hf.2.2.2.1 y).2 (hf.2.2.2.1 y).1
    subst f
    subst g
    exact ⟨hf,hv,hm⟩
  · let w' (s : S) := w s/W
    have mw' : Measurable w' := mw.div_const _
    have bw' (s : S) : 0≤w' s ∧ w' s≤1 :=
      ⟨div_nonneg (bw s).1 Wp.le,(div_le_one Wp).2 (bw s).2⟩
    obtain ⟨F,G,mF,mG,hFG⟩ := standardBorel_unit_marginal_prices mp mq H mw' bw'
    refine ⟨fun z=>W*F z,fun z=>W*G z,measurable_const.mul mF,measurable_const.mul mG,?_⟩
    intro ab
    obtain ⟨⟨mf,mg,bf,bg,cov⟩,hl⟩ := hFG ab
    let f (x : X) := W*F (ab,x)
    let g (y : Y) := W*G (ab,y)
    have pf : physicalPricePair H w W f g := by
      refine ⟨measurable_const.mul mf,measurable_const.mul mg,?_,?_,?_⟩
      · exact fun x=>⟨mul_nonneg Wp.le (bf x).1,by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (bf x).2 Wp.le⟩
      · exact fun y=>⟨mul_nonneg Wp.le (bg y).1,by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (bg y).2 Wp.le⟩
      · intro η hη
        filter_upwards [cov η hη] with s hs
        dsimp [w'] at hs
        rw [div_le_iff₀ Wp] at hs
        dsimp [f,g]
        linarith
    have val : IsLUB (feasibleConeScores H w ab.1.rep ab.2.rep)
        (physicalPriceCost ab.1.rep ab.2.rep f g) := by
      have sc : feasibleConeScores H w ab.1.rep ab.2.rep=(fun v=>W*v) ''
          feasibleConeScores H w' ab.1.rep ab.2.rep := by
        have hi (η : Measure S) : (∫ s,w s ∂η)=W*(∫ s,w' s ∂η) := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact Eventually.of_forall fun s=>by dsimp [w']; field_simp
        ext z
        constructor
        · rintro ⟨η,hη,ha,hb,rfl⟩
          exact ⟨∫ s,w' s ∂η,⟨η,hη,ha,hb,rfl⟩,(hi η).symm⟩
        · rintro ⟨z,⟨η,hη,ha,hb,rfl⟩,rfl⟩
          exact ⟨η,hη,ha,hb,(hi η).symm⟩
      have ce : physicalPriceCost ab.1.rep ab.2.rep f g=
        W*physicalPriceCost ab.1.rep ab.2.rep (fun x=>F (ab,x)) (fun y=>G (ab,y)) := by
        simp only [physicalPriceCost,f,g,mul_assoc,integral_const_mul,mul_add]
      rw [sc,ce]
      constructor
      · rintro _ ⟨v,hv,rfl⟩
        exact mul_le_mul_of_nonneg_left (hl.1 hv) Wp.le
      · intro d hd
        have h : d/W∈upperBounds (feasibleConeScores H w' ab.1.rep ab.2.rep) := by
          intro y hy
          apply (le_div_iff₀ Wp).2
          simpa only [mul_comm y W] using hd ⟨y,hy,rfl⟩
        rw [mul_comm W]
        exact (le_div_iff₀ Wp).1 (hl.2 h)
    exact ⟨pf,val,fun _ _ hp=>val.2
      (physicalWeakDual_bounded mp mq H ab.1.rep ab.2.rep mw bw hp)⟩

#print axioms printed_marginal_price_integer
#print axioms printed_marginal_price_borel

/-- Original measurable representative to the exact quotient budget. -/
def PositiveBudget.toNorm {μ : Measure X} (a : PositiveBudget μ) : NormPositiveBudget μ := by
  let m := memLp_one_iff_integrable.mpr a.2.2.1
  exact ⟨m.toLp a.1,(m.coeFn_toLp).mono fun x h=>by rw [h]; exact a.2.2.2 x⟩

theorem PositiveBudget.rep_toNorm_ae {μ : Measure X} (a : PositiveBudget μ) :
    a.toNorm.rep.1=ᵐ[μ] a.1 :=
  a.toNorm.rep_ae.trans ((memLp_one_iff_integrable.mpr a.2.2.1).coeFn_toLp)

theorem PositiveBudget.budgetLaw_rep_toNorm {μ : Measure X} (a : PositiveBudget μ) :
    budgetLaw a.toNorm.rep=budgetLaw a :=
  withDensity_congr_ae (a.rep_toNorm_ae.mono fun _ h=>congrArg ENNReal.ofReal h)

def marginalPriceSolution {p : S→X} {q : S→Y} {μ : Measure X} {ν : Measure Y}
    (H : SolidMarginalCone p q μ ν) (a : PositiveBudget μ) (b : PositiveBudget ν)
    (w : S→ℝ) (W : ℝ) (f : X→ℝ) (g : Y→ℝ) : Prop :=
  physicalPricePair H w W f g ∧ IsLUB (feasibleConeScores H w a b) (physicalPriceCost a b f g) ∧
    ∀ f' g',physicalPricePair H w W f' g'→physicalPriceCost a b f g≤physicalPriceCost a b f' g'

def normBorelMarginalPrices {p : S→X} {q : S→Y} {μ : Measure X} {ν : Measure Y}
    (H : SolidMarginalCone p q μ ν) (w : S→ℝ) (W : ℝ)
    (F : (NormPositiveBudget μ×NormPositiveBudget ν)×X→ℝ)
    (G : (NormPositiveBudget μ×NormPositiveBudget ν)×Y→ℝ) : Prop :=
  Measurable F ∧ Measurable G ∧ ∀ ab, marginalPriceSolution H ab.1.rep ab.2.rep w W
    (fun x=>F (ab,x)) (fun y=>G (ab,y))

/-- The same Borel price choice may be taken integer-valued whenever the
original score is integer-valued. The orientation at zero is fixed before
any budget arrives and does not require a parameter-dependent null-set choice. -/
theorem printed_marginal_price_borel_integer
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : SolidMarginalCone p q μ ν) {w : S→ℝ} {W : ℝ} (hW : 0≤W)
    (mw : Measurable w) (bw : ∀ s,0≤w s ∧ w s≤W)
    (integerScore : ∀ s,∃ i : ℤ,w s=i) :
    ∃ F G, normBorelMarginalPrices H w W F G ∧
      (∀ ab x,∃ i : ℤ,F (ab,x)=i) ∧ ∀ ab y,∃ i : ℤ,G (ab,y)=i := by
  obtain ⟨nw,nb⟩ := integer_score_nat_bound hW bw integerScore
  obtain ⟨F,G,mF,mG,h⟩ := printed_marginal_price_borel mp mq H
    (W:=(⌊W⌋₊:ℕ)) (Nat.cast_nonneg _) mw nb
  refine ⟨fun z=>marginalCeil (F z) 0,fun z=>marginalFloor (G z) 0,?_,
    fun ab x=>⟨_,rfl⟩,fun ab y=>⟨_,rfl⟩⟩
  refine ⟨measurable_marginalCeil mF measurable_const,measurable_marginalFloor mG measurable_const,?_⟩
  intro ab
  obtain ⟨hs,hv,hm⟩ := h ab
  obtain ⟨⟨mf,mg,bf,bg,cov⟩,e⟩ := integer_marginal_round_zero H ab.1.rep ab.2.rep integerScore hs hm
  have hl : IsLUB (feasibleConeScores H w ab.1.rep ab.2.rep)
      (physicalPriceCost ab.1.rep ab.2.rep
        (fun x=>marginalCeil (F (ab,x)) 0) (fun y=>marginalFloor (G (ab,y)) 0)) := by
    rw [e]
    exact hv
  refine ⟨⟨mf,mg,fun x=>⟨(bf x).1,(bf x).2.trans nw⟩,
    fun y=>⟨(bg y).1,(bg y).2.trans nw⟩,cov⟩,hl,?_⟩
  intro f' g' hp
  exact hl.2 (physicalWeakDual_bounded mp mq H ab.1.rep ab.2.rep mw bw hp)

/-- Theorem 7.1.1 in its original probability-reference setting, with the
three printed clauses bundled. The Borel clause is conditional on the
two reference spaces, not on the source or on the cone. -/
theorem printed_7_1_1_marginal_prices
    {p : S→X} {q : S→Y} (mp : Measurable p) (mq : Measurable q)
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : SolidMarginalCone p q μ ν) {w : S→ℝ} {W : ℝ} (hW : 0≤W)
    (mw : Measurable w) (bw : ∀ s,0≤w s ∧ w s≤W) :
    (∀ a : PositiveBudget μ,∀ b : PositiveBudget ν,∃ f g,marginalPriceSolution H a b w W f g) ∧
    ((∀ s,∃ i : ℤ,w s=i)→∀ a : PositiveBudget μ,∀ b : PositiveBudget ν,
      ∃ f g,marginalPriceSolution H a b w W f g ∧ (∀ x,∃ i : ℤ,f x=i) ∧
        ∀ y,∃ i : ℤ,g y=i) ∧
    (StandardBorelSpace X→StandardBorelSpace Y→∃ F G,normBorelMarginalPrices H w W F G) := by
  refine ⟨fun a b=>printed_marginal_price_value mp mq H a b hW mw bw,?_,?_⟩
  · intro intW a b
    obtain ⟨f,g,hp,hf,hg,hv,hm⟩ := printed_marginal_price_integer mp mq H a b hW mw bw intW
    exact ⟨f,g,⟨hp,hv,hm⟩,hf,hg⟩
  · intro hX hY
    exact printed_marginal_price_borel mp mq H hW mw bw

#print axioms budget_as_rnDeriv
#print axioms PositiveBudget.budgetLaw_rep_toNorm
#print axioms printed_marginal_price_borel_integer
#print axioms printed_7_1_1_marginal_prices

end
end InvariantsUniversality.Transport.MarginalPrice
