module

public import SmoothAgreement
public import KellererBorel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

open scoped Classical Topology BigOperators ENNReal
open Set Filter MeasureTheory Metric
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.MomentSchedule
open InvariantsUniversality.Transport.SmoothAgreement
open InvariantsUniversality.Transport.Capacity

namespace InvariantsUniversality.Transport.ContinuousPotentials

section Envelope

variable {Z T : Type*} [PseudoMetricSpace Z]

private theorem lipschitz_sSup_family [Nonempty T] (k : NNReal) (f : Z → T → ℝ)
    (hB : ∀ z, BddAbove (range (f z)))
    (hLip : ∀ z z' t, f z t ≤ f z' t + (k : ℝ) * dist z z') :
    LipschitzWith k (fun z => sSup (range (f z))) := by
  have H (z z' : Z) : sSup (range (f z)) ≤ sSup (range (f z')) + (k : ℝ)*dist z z' := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    exact (hLip z z' t).trans (add_le_add (le_csSup (hB z') (mem_range_self t)) le_rfl)
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  rw [Real.dist_eq,abs_le]
  constructor
  · have h := H z' z
    rw [dist_comm z' z] at h
    linarith
  · linarith [H z z']

/-- Bounded sup-convolution at slope n+1. -/
@[expose] noncomputable def upperLipschitzEnvelope (c : Z → ℝ) (n : ℕ) (z : Z) : ℝ :=
  sSup (range fun y => c y - ((n : ℝ)+1)*dist z y)

private theorem upperLipschitzEnvelope_range_bounded (c : Z → ℝ) (M : ℝ) (hb : ∀ z, |c z| ≤ M)
    (n : ℕ) (z : Z) : BddAbove (range fun y => c y - ((n : ℝ)+1)*dist z y) := by
  refine ⟨M,?_⟩
  rintro _ ⟨y,rfl⟩
  exact (sub_le_self _ (mul_nonneg (by positivity) dist_nonneg)).trans (le_trans (le_abs_self _) (hb y))

private theorem upperLipschitzEnvelope_le_bound (c : Z → ℝ) (M : ℝ) (hb : ∀ z, |c z| ≤ M)
    (n : ℕ) (z : Z) : upperLipschitzEnvelope c n z ≤ M := by
  let : Nonempty Z := ⟨z⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨y,rfl⟩
  exact (sub_le_self _ (mul_nonneg (by positivity) dist_nonneg)).trans (le_trans (le_abs_self _) (hb y))

private theorem le_upperLipschitzEnvelope (c : Z → ℝ) (M : ℝ) (hb : ∀ z, |c z| ≤ M)
    (n : ℕ) (z : Z) : c z ≤ upperLipschitzEnvelope c n z := by
  have H := le_csSup (upperLipschitzEnvelope_range_bounded c M hb n z)
    (mem_range_self z)
  unfold upperLipschitzEnvelope
  simpa only [dist_self,mul_zero,sub_zero] using H

/-- The envelopes are Lipschitz, have the same uniform bound, decrease,
and converge pointwise to the given bounded upper semicontinuous cost. -/
theorem bounded_usc_upper_lipschitz_envelope (c : Z → ℝ) (M : ℝ) (hb : ∀ z, |c z| ≤ M)
    (hc : UpperSemicontinuous c) :
    (∀ n : ℕ, LipschitzWith ((n : NNReal)+1) (upperLipschitzEnvelope c n)) ∧
    (∀ n z, |upperLipschitzEnvelope c n z| ≤ M) ∧
    (∀ z, Antitone (fun n => upperLipschitzEnvelope c n z)) ∧
    ∀ z, Tendsto (fun n => upperLipschitzEnvelope c n z) atTop (𝓝 (c z)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    cases isEmpty_or_nonempty Z with
    | inl h => exact LipschitzWith.of_dist_le_mul fun x _ => (h.false x).elim
    | inr h =>
      apply lipschitz_sSup_family ((n : NNReal)+1) (fun z y => c y - ((n : ℝ)+1)*dist z y)
        (upperLipschitzEnvelope_range_bounded c M hb n)
      intro z z' y
      have H := mul_le_mul_of_nonneg_left (dist_triangle z' z y) (show 0 ≤ (n : ℝ)+1 by positivity)
      rw [mul_add,dist_comm z' z] at H
      push_cast
      linarith
  · intro n z
    exact abs_le.mpr ⟨((abs_le.mp (hb z)).1).trans (le_upperLipschitzEnvelope c M hb n z),
      upperLipschitzEnvelope_le_bound c M hb n z⟩
  · intro z n m hnm
    let : Nonempty Z := ⟨z⟩
    apply csSup_le (range_nonempty _)
    rintro _ ⟨y,rfl⟩
    have H := le_csSup (upperLipschitzEnvelope_range_bounded c M hb n z) (mem_range_self y)
    apply le_trans _ H
    have hn : (n : ℝ)+1 ≤ (m : ℝ)+1 := by exact add_le_add (Nat.cast_le.mpr hnm) le_rfl
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hn dist_nonneg) _
  · intro z
    let : Nonempty Z := ⟨z⟩
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hc z (c z + ε/2) (by linarith))
    obtain ⟨N,hN⟩ := exists_nat_gt ((2*M)/δ)
    refine ⟨N,fun n hn => ?_⟩
    have hn' : (2*M)/δ ≤ (n : ℝ)+1 := hN.le.trans
      ((Nat.cast_le.mpr hn).trans (by linarith))
    have hprod : 2*M ≤ ((n : ℝ)+1)*δ := (div_le_iff₀ hδ).mp hn'
    have hu : upperLipschitzEnvelope c n z ≤ c z + ε/2 := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨y,rfl⟩
      by_cases hy : y ∈ ball z δ
      · exact (sub_le_self _ (mul_nonneg (by positivity) dist_nonneg)).trans (hball hy).le
      · have hy' : δ ≤ dist z y := by simpa only [mem_ball,dist_comm y z,not_lt] using hy
        have H := hprod.trans (mul_le_mul_of_nonneg_left hy' (show 0 ≤ (n : ℝ)+1 by positivity))
        linarith [(abs_le.mp (hb y)).2,(abs_le.mp (hb z)).1]
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_upperLipschitzEnvelope c M hb n z))]
    linarith

end Envelope

section CompactMaximum

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]

/-- Monotone continuous upper approximation is sufficient both for a
maximizer and for uniformly close optimal values on a compact body. -/
theorem compact_antitone_continuous_upper_max_approx
    (f : S → ℝ) (F : ℕ → S → ℝ) (hF : ∀ n, Continuous (F n))
    (ha : ∀ x, Antitone (fun n => F n x)) (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∃ x : S, (∀ y : S, f y ≤ f x) ∧
      ∀ ε > (0 : ℝ), ∃ n : ℕ, ∀ y : S, F n y ≤ f x + ε := by
  have hle (x : S) (n : ℕ) : f x ≤ F n x :=
    le_of_tendsto (hlim x) ((eventually_ge_atTop n).mono fun _ hm => ha x hm)
  have hf : UpperSemicontinuous f := by
    intro x y hy
    obtain ⟨n,hn⟩ := ((hlim x).eventually_lt_const hy).exists
    exact (((hF n).tendsto x).eventually_lt_const hn).mono fun z hz => (hle z n).trans_lt hz
  obtain ⟨x,hx,hmax⟩ := quotaSupport_attained f hf
  have hM (y : S) : f y ≤ f x := (hmax y).trans_eq hx.symm
  refine ⟨x,hM,?_⟩
  intro ε hε
  by_contra! hn
  let C (n : ℕ) : Set S := {y | f x + ε ≤ F n y}
  have hC (n : ℕ) : IsClosed (C n) := isClosed_le continuous_const (hF n)
  have hN (n : ℕ) : (C n).Nonempty := (hn n).imp fun y hy => hy.le
  have hA (n : ℕ) : C (n+1) ⊆ C n :=
    fun y hy => hy.trans (ha y (Nat.le_succ n))
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hA hN
    (hC 0).isCompact hC
  have H : f x + ε ≤ f y := ge_of_tendsto' (hlim y) (fun n => mem_iInter.mp hy n)
  linarith [hM y]

end CompactMaximum

section MarginalDefinition

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]

/-- Marginal price values from bounded continuous pointwise majorants. -/
@[expose] def continuousMarginalMajorantCosts (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) : Set ℝ :=
  {v | ∃ (f : BoundedContinuousFunction X ℝ) (g : BoundedContinuousFunction Y ℝ),
    (∀ x y, c (x,y) ≤ f x + g y) ∧
    (∫ x, f x ∂(μ : Measure X)) + (∫ y, g y ∂(ν : Measure Y)) = v}

end MarginalDefinition

section MarginalPotentials

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

omit [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] in
private theorem improve_left_majorant [Nonempty X] [Nonempty Y]
    (c : X × Y → ℝ) (M : ℝ) (hb : ∀ z, |c z| ≤ M) (k : NNReal)
    (hLip : ∀ x x' y, c (x,y) ≤ c (x',y) + (k : ℝ)*dist x x')
    (f : X → ℝ) (g : Y → ℝ) (hf : ∀ x y, c (x,y) ≤ f x + g y) :
    ∃ F : BoundedContinuousFunction X ℝ,
      (∀ x, F x ≤ f x) ∧ ∀ x y, c (x,y) ≤ F x + g y := by
  let ψ (x : X) (y : Y) := c (x,y) - g y
  let F (x : X) := sSup (range (ψ x))
  have hB (x : X) : BddAbove (range (ψ x)) := by
    refine ⟨f x,?_⟩
    rintro _ ⟨y,rfl⟩
    exact sub_le_iff_le_add.mpr (hf x y)
  have hLip' : LipschitzWith k F := lipschitz_sSup_family k ψ hB fun x x' y => by
    have H := hLip x x' y
    dsimp only [ψ]
    linarith
  let x₀ : X := Classical.choice ‹Nonempty X›
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb (x₀,y₀))
  have hlow (x : X) : -M - g y₀ ≤ F x := by
    have H := le_csSup (hB x) (mem_range_self y₀)
    exact (sub_le_sub_right (abs_le.mp (hb (x,y₀))).1 _).trans H
  have hup (x : X) : F x ≤ 2*M+f x₀ := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨y,rfl⟩
    dsimp only [ψ]
    linarith [hf x₀ y,(abs_le.mp (hb (x₀,y))).1,(abs_le.mp (hb (x,y))).2]
  have hn (x : X) : ‖F x‖ ≤ 2*M + |f x₀| + |g y₀| := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hlow x,hup x,abs_nonneg (f x₀),abs_nonneg (g y₀),
      le_abs_self (f x₀),le_abs_self (g y₀)]
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup F hLip'.continuous _ hn,?_,?_⟩
  · intro x
    apply csSup_le (range_nonempty _)
    rintro _ ⟨y,rfl⟩
    exact sub_le_iff_le_add.mpr (hf x y)
  · intro x y
    exact sub_le_iff_le_add.mp (le_csSup (hB x) (mem_range_self y))

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] in
/-- Two explicit c-transforms: any pointwise cover of a bounded Lipschitz
cost can be decreased coordinatewise to bounded continuous potentials.
The original cover need not itself be bounded or continuous. -/
theorem bounded_lipschitz_cover_continuous_repair [Nonempty X] [Nonempty Y]
    (c : X × Y → ℝ) (M : ℝ) (hb : ∀ z, |c z| ≤ M) (k : NNReal) (hc : LipschitzWith k c)
    (f : X → ℝ) (g : Y → ℝ) (hcov : ∀ x y, c (x,y) ≤ f x + g y) :
    ∃ (F : BoundedContinuousFunction X ℝ) (G : BoundedContinuousFunction Y ℝ),
      (∀ x, F x ≤ f x) ∧ (∀ y, G y ≤ g y) ∧ ∀ x y, c (x,y) ≤ F x + G y := by
  have hL (x x' : X) (y : Y) : c (x,y) ≤ c (x',y) + (k : ℝ) * dist x x' := by
    have H := hc.dist_le_mul (x,y) (x',y)
    rw [Real.dist_eq,Prod.dist_eq] at H
    simp only [dist_self,max_eq_left dist_nonneg] at H
    linarith [(abs_le.mp H).2]
  have hR (y y' : Y) (x : X) : c (x,y) ≤ c (x,y') + (k : ℝ) * dist y y' := by
    have H := hc.dist_le_mul (x,y) (x,y')
    rw [Real.dist_eq,Prod.dist_eq] at H
    simp only [dist_self,max_eq_right dist_nonneg] at H
    linarith [(abs_le.mp H).2]
  obtain ⟨F,hF,hcovF⟩ := improve_left_majorant c M hb k hL f g hcov
  obtain ⟨G,hG,hcovG⟩ := improve_left_majorant (fun p : Y × X => c (p.2,p.1)) M
    (fun z => hb (z.2,z.1)) k hR g F (fun y x => (hcovF x y).trans_eq (add_comm _ _))
  exact ⟨F,G,hF,hG,fun x y => (hcovG y x).trans_eq (add_comm _ _)⟩

variable [PolishSpace X] [PolishSpace Y]

private theorem lipschitz_near_continuous_price
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (M : ℝ) (hb : ∀ z, |c z| ≤ M) (k : NNReal) (hc : LipschitzWith k c)
    (v : ℝ) (hv : ∀ p : CompactQuotaLaw μ ν, (∫ z, c z ∂p.measure) ≤ v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a ∈ continuousMarginalMajorantCosts μ ν c, a ≤ v + ε := by
  let : Nonempty X := μ.nonempty
  let : Nonempty Y := ν.nonempty
  obtain ⟨w,hpr,hdu⟩ := bounded_borel_marginal_dual μ ν (fun z => -c z)
    hc.continuous.measurable.neg M (fun z => by simpa only [abs_neg] using hb z)
  have hw : -v ≤ w := hpr.2 (by
    rintro _ ⟨p,rfl⟩
    change -v ≤ ∫ z, -c z ∂p.measure
    rw [integral_neg]
    exact neg_le_neg (hv p))
  have hlt : -v-ε < w := by linarith
  have hex : ∃ a ∈ realMarginalMinorantCosts μ ν (fun z => -c z), -v-ε < a := by
    by_contra! h
    exact hlt.not_ge (hdu.2 h)
  obtain ⟨_,⟨u,z,_,_,huI,hzI,hcov,rfl⟩,ha⟩ := hex
  have hcov' (x y) : c (x,y) ≤ (-u) x + (-z) y := by
    have H := neg_le_neg (hcov x y)
    simpa only [Pi.neg_apply,neg_add,neg_neg] using H
  obtain ⟨F,G,hF,hG,hFG⟩ := bounded_lipschitz_cover_continuous_repair c M hb k hc (-u) (-z) hcov'
  refine ⟨_,⟨F,G,hFG,rfl⟩,?_⟩
  have h1 := integral_mono (F.integrable (μ : Measure X)) huI.neg hF
  have h2 := integral_mono (G.integrable (ν : Measure Y)) hzI.neg hG
  simp only [Pi.neg_apply,integral_neg] at h1 h2
  linarith

omit [PolishSpace X] [PolishSpace Y] in
private theorem continuous_majorant_weak (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (p : CompactQuotaLaw μ ν) (hc : Integrable c p.measure)
    {a : ℝ} (ha : a ∈ continuousMarginalMajorantCosts μ ν c) :
    (∫ z, c z ∂p.measure) ≤ a := by
  obtain ⟨f,g,hcov,rfl⟩ := ha
  have hfI : Integrable f (p.measure.map Prod.fst) :=
    compactQuotaLaw_map_fst p ▸ f.integrable (μ : Measure X)
  have hgI : Integrable g (p.measure.map Prod.snd) :=
    compactQuotaLaw_map_snd p ▸ g.integrable (ν : Measure Y)
  have hf := hfI.comp_measurable measurable_fst
  have hg := hgI.comp_measurable measurable_snd
  calc
    _ ≤ ∫ z, f z.1 + g z.2 ∂p.measure := integral_mono hc (hf.add hg) (fun z => hcov z.1 z.2)
    _ = _ := by
      have hsum : (∫ z, f z.1 + g z.2 ∂p.measure) =
          (∫ z, f z.1 ∂p.measure) + (∫ z, g z.2 ∂p.measure) := by
        simpa only [Function.comp_apply] using integral_add hf hg
      rw [hsum,← integral_map measurable_fst.aemeasurable hfI.aestronglyMeasurable,
        ← integral_map measurable_snd.aemeasurable hgI.aestronglyMeasurable,
        compactQuotaLaw_map_fst,compactQuotaLaw_map_snd]

/-- Upper semicontinuous bounded scores on Polish marginals have the
claimed primal maximum and exact bounded-continuous-potential dual.
The near-price construction uses pointwise c-transforms after a
monotone Lipschitz majorant, rather than restricting measurable prices
by fiat. Neither dual attainment nor compact marginals are assumed. -/
theorem polish_bounded_usc_continuous_marginal_dual
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : UpperSemicontinuous c) (M : ℝ) (hb : ∀ z, |c z| ≤ M) :
    IsGreatest (range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure)
      (quotaSupport (fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure)) ∧
    IsGLB (continuousMarginalMajorantCosts μ ν c)
      (quotaSupport (fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure)) := by
  let : CompactSpace (CompactQuotaLaw μ ν) :=
    isCompact_iff_compactSpace.mp (isCompact_probabilityCouplings_polish μ ν)
  let : Nonempty (CompactQuotaLaw μ ν) := by
    let γ : ProbabilityMeasure (X × Y) := ⟨(μ : Measure X).prod (ν : Measure Y),inferInstance⟩
    refine ⟨⟨γ,Subtype.ext ?_,Subtype.ext ?_⟩⟩
    · change ((μ : Measure X).prod (ν : Measure Y)).map Prod.fst = (μ : Measure X)
      simp
    · change ((μ : Measure X).prod (ν : Measure Y)).map Prod.snd = (ν : Measure Y)
      simp
  obtain ⟨hLip,hB,hA,hlim⟩ := bounded_usc_upper_lipschitz_envelope c M hb hc
  let f (p : CompactQuotaLaw μ ν) := ∫ z, c z ∂p.measure
  let F (n : ℕ) (p : CompactQuotaLaw μ ν) := ∫ z, upperLipschitzEnvelope c n z ∂p.measure
  have hF (n : ℕ) : Continuous (F n) := by
    let V := BoundedContinuousFunction.ofNormedAddCommGroup (upperLipschitzEnvelope c n)
      (hLip n).continuous M (fun z => by simpa only [Real.norm_eq_abs] using hB n z)
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction V).comp continuous_subtype_val
  have hI (p : CompactQuotaLaw μ ν) (n : ℕ) :
      Integrable (upperLipschitzEnvelope c n) p.measure :=
    Integrable.of_bound (hLip n).continuous.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hB n z)
  have hfI (p : CompactQuotaLaw μ ν) : Integrable c p.measure :=
    Integrable.of_bound hc.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)
  have hFa (p : CompactQuotaLaw μ ν) : Antitone (fun n => F n p) :=
    fun _ _ h => integral_mono (hI p _) (hI p _) (fun z => hA z h)
  have hFl (p : CompactQuotaLaw μ ν) : Tendsto (fun n => F n p) atTop (𝓝 (f p)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hLip n).continuous.measurable.aestronglyMeasurable)
      (integrable_const M) (fun n => Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using hB n z) (Eventually.of_forall hlim)
  obtain ⟨p,hM,happ⟩ := compact_antitone_continuous_upper_max_approx f F hF hFa hFl
  have hg : IsGreatest (range f) (f p) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨q,rfl⟩
    exact hM q
  change IsGreatest (range f) (quotaSupport f) ∧ IsGLB (continuousMarginalMajorantCosts μ ν c) (quotaSupport f)
  rw [quotaSupport,hg.csSup_eq]
  refine ⟨hg,⟨?_,?_⟩⟩
  · intro a ha
    exact continuous_majorant_weak μ ν c p (hfI p) ha
  · intro a ha
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n,hn⟩ := happ (ε/2) (half_pos hε)
    obtain ⟨b,⟨u,v,huv,hb'⟩,hval⟩ := lipschitz_near_continuous_price μ ν
      (upperLipschitzEnvelope c n) M (hB n) ((n : NNReal)+1) (hLip n) (f p + ε/2) hn
      (ε/2) (half_pos hε)
    have hb'' : b ∈ continuousMarginalMajorantCosts μ ν c := ⟨u,v,fun x y =>
      (le_upperLipschitzEnvelope c M hb n (x,y)).trans (huv x y),hb'⟩
    linarith [ha hb'']

end MarginalPotentials

section SmoothPricedCost

variable {X I : Type*}

/-- The closed agreement indicator plus the actual finite signed moment penalty. -/
@[expose] noncomputable def agreementPricedCost (E : Set (X × X)) (f : I → X × X → ℝ)
    (m : I →₀ ℝ) (z : X × X) : ℝ :=
  E.indicator (fun _ => 1) z + momentPrice m (fun i => f i z)

variable [t : TopologicalSpace X] [PolishSpace X] [mX : MeasurableSpace X] [BorelSpace X]

/-- The literal continuous-marginal-potential assertion following VII
Theorem 13.3.1: one common finer Polish topology, unchanged Borel space,
every finite signed price, the original agreement indicator plus its
continuous signed penalty, and bounded continuous pointwise majorants
on those very refined marginal spaces. -/
theorem smooth_agreement_every_inner_price_has_continuous_marginal_dual
    (E : Set (X × X)) (q : X → ℕ → Bool) (hq : Measurable q)
    (hE : ∀ x y, (x,y) ∈ E ↔ q x = q y)
    (μ ν : ProbabilityMeasure X) (f : I → X × X → ℝ) (hf : ∀ i, Continuous (f i))
    (M : I → ℝ) (hb : ∀ i z, |f i z| ≤ M i) :
    ∃ t' : TopologicalSpace X, t' ≤ t ∧ @PolishSpace X t' ∧ @borel X t' = mX ∧
      @Continuous X (ℕ → Bool) t' _ q ∧
      @IsClosed (X × X) (@instTopologicalSpaceProd X X t' t') E ∧
      ∀ m : I →₀ ℝ,
        IsGreatest (range fun p : CompactQuotaLaw μ ν => p.measure.real E +
          momentPrice m (fun i => ∫ z, f i z ∂p.measure))
          (quotaSupport (fun p : CompactQuotaLaw μ ν => p.measure.real E +
            momentPrice m (fun i => ∫ z, f i z ∂p.measure))) ∧
        IsGLB (@continuousMarginalMajorantCosts X X t' t' mX mX μ ν (agreementPricedCost E f m))
          (quotaSupport (fun p : CompactQuotaLaw μ ν => p.measure.real E +
            momentPrice m (fun i => ∫ z, f i z ∂p.measure))) := by
  obtain ⟨t',hle,hpol,hB,hq'⟩ := smooth_classifier_finer_polish_same_borel q hq
  have hFc (i : I) : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X t' t') _ (f i) := by
    have H : @Continuous (X × X) (X × X) (@instTopologicalSpaceProd X X t' t')
      (@instTopologicalSpaceProd X X t t) id :=
      continuous_id_of_le (TopologicalSpace.prod_mono hle hle)
    have HH := @Continuous.comp (X × X) (X × X) ℝ (@instTopologicalSpaceProd X X t' t')
      (@instTopologicalSpaceProd X X t t) _ id (f i) (hf i) H
    simpa only [Function.comp_id] using HH
  let : TopologicalSpace X := t'
  let : PolishSpace X := hpol
  let : BorelSpace X := ⟨hB.symm⟩
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric _
  have hEc : IsClosed E := by
    have H := isClosed_eq (hq'.comp continuous_fst) (hq'.comp continuous_snd)
    convert H using 1
    ext z
    exact hE z.1 z.2
  refine ⟨t',hle,hpol,hB,hq',hEc,?_⟩
  intro m
  let G (z : X × X) := momentPrice m (fun i => f i z)
  let w := agreementPricedCost E f m
  have hG : Continuous G := by
    simp only [G,momentPrice,Finsupp.sum]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hFc i)
  have hW : UpperSemicontinuous w :=
    (hEc.upperSemicontinuous_indicator (show 0 ≤ (1 : ℝ) by norm_num)).add hG.upperSemicontinuous
  let B : ℝ := 1 + ∑ i ∈ m.support, |m i| * M i
  have hbW (z : X × X) : |w z| ≤ B := by
    have hi : |E.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
      by_cases hz : z ∈ E <;> simp [hz]
    have hg : |G z| ≤ ∑ i ∈ m.support, |m i| * M i := by
      unfold G momentPrice Finsupp.sum
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb i z) (abs_nonneg _))
    exact (abs_add_le _ _).trans (add_le_add hi hg)
  have hval (p : CompactQuotaLaw μ ν) :
      (∫ z, w z ∂p.measure) = p.measure.real E + momentPrice m (fun i => ∫ z, f i z ∂p.measure) := by
    have hFi (i : I) : Integrable (f i) p.measure :=
      Integrable.of_bound (hFc i).measurable.aestronglyMeasurable (M i)
        (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb i z)
    have hGi : Integrable G p.measure := by
      simp only [G,momentPrice,Finsupp.sum]
      exact integrable_finsetSum _ fun i _ => (hFi i).const_mul _
    have hEi : Integrable (E.indicator (1 : X × X → ℝ)) p.measure :=
      (integrable_const _).indicator hEc.measurableSet
    change (∫ z, E.indicator 1 z + G z ∂p.measure) = _
    rw [integral_add hEi hGi,integral_indicator_one hEc.measurableSet]
    congr 1
    simp only [G,momentPrice,Finsupp.sum]
    rw [integral_finsetSum _ (fun i _ => (hFi i).const_mul _)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul (m i) (f i)
  have H := polish_bounded_usc_continuous_marginal_dual μ ν w hW B hbW
  simpa only [w,hval] using H

end SmoothPricedCost

end InvariantsUniversality.Transport.ContinuousPotentials

