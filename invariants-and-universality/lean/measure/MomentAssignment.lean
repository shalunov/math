module
public import PurificationSequences
import all PurificationGeometry
import all PurificationSequences
public section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 700000

/-- Midpoint extremality for compact laws; only separating continuous
coordinate reads are used, so the carrier itself need not be linear. -/
theorem compact_coordinate_midpoint_extreme {K J : Type*} [TopologicalSpace K] [T2Space K]
    (S : Set K) (hS : IsCompact S) (hN : S.Nonempty)
    (f : J → K → ℝ) (hf : ∀ j, Continuous (f j))
    (hSep : ∀ x ∈ S, ∀ y ∈ S, (∀ j, f j x=f j y) → x=y)
    (H : K→K→K→Prop)
    (hm : ∀ {x y z}, H x y z → ∀ j, f j x+f j y=f j z+f j z) :
    ∃ z ∈ S, ∀ x ∈ S, ∀ y ∈ S, H x y z → x=z ∧ y=z := by
  let face (T : Set K) :=
    ∀ z ∈ T, ∀ x ∈ S, ∀ y ∈ S, H x y z → x∈T ∧ y∈T
  let candidates : Set (Set K) := {T | T⊆S ∧ T.Nonempty ∧ IsClosed T ∧ face T}
  have hS' : S∈candidates := ⟨le_rfl,hN,hS.isClosed,fun _ _ _ hx _ hy _ => ⟨hx,hy⟩⟩
  obtain ⟨T,hT⟩ := zorn_superset candidates (fun F hF hChain => by
    by_cases hE : F=∅
    · subst F
      exact ⟨S,hS',by simp⟩
    have hFN : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hE
    let _ : Nonempty F := hFN.to_subtype
    refine ⟨⋂₀ F, ⟨?_,?_,isClosed_sInter fun U hU => (hF hU).2.2.1,?_⟩,
      fun U hU => sInter_subset_of_mem hU⟩
    · obtain ⟨U,hU⟩ := hFN
      exact (sInter_subset_of_mem hU).trans (hF hU).1
    · rw [sInter_eq_iInter]
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun U : F => U.1) (fun U V => ?_) (fun U => (hF U.2).2.1)
        (fun U => hS.of_isClosed_subset (hF U.2).2.2.1 (hF U.2).1)
        (fun U => (hF U.2).2.2.1)
      obtain h | h := hChain.total U.2 V.2
      · exact ⟨U,le_rfl,h⟩
      · exact ⟨V,h,le_rfl⟩
    · intro z hz x hx y hy h
      exact ⟨mem_sInter.mpr fun U hU => ((hF hU).2.2.2 z (mem_sInter.mp hz U hU) x hx y hy h).1,
        mem_sInter.mpr fun U hU => ((hF hU).2.2.2 z (mem_sInter.mp hz U hU) x hx y hy h).2⟩)
  obtain ⟨hSub,⟨z,hz⟩,hClos,hFace⟩ := hT.prop
  have hsing (x : K) (hx : x∈T) : x=z := by
    apply hSep x (hSub hx) z (hSub hz)
    intro j
    obtain ⟨v,hv,hMin⟩ := (hS.of_isClosed_subset hClos hSub).exists_isMinOn ⟨z,hz⟩ (hf j).continuousOn
    let U := T ∩ {w | f j w=f j v}
    have hU : U∈candidates := by
      refine ⟨inter_subset_left.trans hSub,⟨v,hv,rfl⟩,hClos.inter (isClosed_eq (hf j) continuous_const),?_⟩
      intro w hw a ha b hb h
      have hh := hFace w hw.1 a ha b hb h
      have he := hm h j
      have hw': f j w=f j v := hw.2
      rw [hw'] at he
      have ha' : f j v≤f j a := hMin hh.1
      have hb' : f j v≤f j b := hMin hh.2
      have e1 : f j a=f j v := by linarith
      have e2 : f j b=f j v := by linarith
      exact ⟨⟨hh.1,e1⟩,⟨hh.2,e2⟩⟩
    have he : U=T := (hT.eq_of_ge hU inter_subset_left).symm
    exact ((he.symm ▸ hx : x∈U).2).trans ((he.symm ▸ hz : z∈U).2).symm
  refine ⟨z,hSub hz,fun x hx y hy h => ?_⟩
  obtain ⟨hx',hy'⟩ := hFace z hz x hx y hy h
  exact ⟨hsing x hx',hsing y hy'⟩

#print axioms compact_coordinate_midpoint_extreme

section RawCompact
variable {X : Type*} [MeasurableSpace X]

local notation "A₀" => measurableConcreteSetAlgebra X
local notation "Ev" => (ConcreteSetAlgebra.Event (measurableConcreteSetAlgebra X))

/-- Finite additive event coordinates bounded by a fixed physical law.
The domination will force literal countable additivity. -/
def dominatedRawEventTable (μ : Measure X) : Set (Ev → ℝ≥0∞) :=
  {u | (∀ C, u C ≤ μ C.1) ∧
       u ⟨∅,MeasurableSet.empty⟩=0 ∧
       ∀ C D : Ev, Disjoint C.1 D.1 →
          u ⟨C.1∪D.1,(show MeasurableSet C.1 from C.2).union D.2⟩ = u C+u D}

theorem dominatedRawEventTable_isClosed (μ : Measure X) :
    IsClosed (dominatedRawEventTable μ) := by
  let S := dominatedRawEventTable μ
  have he : S = (⋂ C : Ev, {u | u C≤μ C.1}) ∩
      {u | u ⟨∅,MeasurableSet.empty⟩=0} ∩
      ⋂ C : Ev, ⋂ D : Ev, ⋂ h : Disjoint C.1 D.1,
        {u | u ⟨C.1∪D.1,(show MeasurableSet C.1 from C.2).union D.2⟩=u C+u D} := by
    ext u
    simp only [S,dominatedRawEventTable,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    tauto
  change IsClosed S
  rw [he]
  exact ((isClosed_iInter (fun C => isClosed_le (continuous_apply C) continuous_const)).inter
    (isClosed_eq (continuous_apply _) continuous_const)).inter
    (isClosed_iInter fun C => isClosed_iInter fun D => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) ((continuous_apply C).add (continuous_apply D)))

abbrev DominatedRawRow (μ : Measure X) := {u // u∈dominatedRawEventTable μ}

instance (μ : Measure X) : CompactSpace (DominatedRawRow μ) :=
  isCompact_iff_compactSpace.mp (dominatedRawEventTable_isClosed μ).isCompact

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem dominatedRawRow_exists_measure (v : DominatedRawRow μ) :
    ∃ ρ : Measure X, ∀ C : Ev, ρ C.1=v.1 C := by
  let d : FinitePositiveEventCharge A₀ := ⟨v.1,v.2.2.1,
    ne_top_of_le_ne_top (measure_ne_top μ univ) (v.2.1 _),v.2.2.2⟩
  exact rawCharge_toMeasure_of_rankTail d (fun _ => μ) (fun _ => 0) tendsto_const_nhds
    (fun n U => by simpa using v.2.1 U)

def DominatedRawRow.law (v : DominatedRawRow μ) : Measure X :=
  Classical.choose (dominatedRawRow_exists_measure μ v)

theorem DominatedRawRow.law_event (v : DominatedRawRow μ) (C : Ev) :
    v.law μ C.1 = v.1 C := Classical.choose_spec (dominatedRawRow_exists_measure μ v) C

theorem DominatedRawRow.law_le (v : DominatedRawRow μ) : v.law μ ≤ μ :=
  Measure.le_iff.mpr fun C hC => (v.law_event μ ⟨C,hC⟩).trans_le (v.2.1 ⟨C,hC⟩)

instance (v : DominatedRawRow μ) : IsFiniteMeasure (v.law μ) :=
  isFiniteMeasure_of_le _ (v.law_le μ)

def dominatedRawRow_of_law (ρ : Measure X) (h : ρ≤μ) : DominatedRawRow μ :=
  ⟨fun C => ρ C.1,fun C => h C.1,measure_empty,fun _ D hd => measure_union hd D.2⟩

theorem dominatedRawRow_of_law_exact (ρ : Measure X) (h : ρ≤μ) :
    (dominatedRawRow_of_law μ ρ h).law μ = ρ :=
  Measure.ext fun C hC => (dominatedRawRow_of_law μ ρ h).law_event μ ⟨C,hC⟩

theorem DominatedRawRow.law_injective : Injective (DominatedRawRow.law μ) := by
  intro u v h
  apply Subtype.ext
  funext C
  rw [← u.law_event μ C,← v.law_event μ C,h]

theorem DominatedRawRow.continuous_event (C : Ev) :
    Continuous (fun v : DominatedRawRow μ => v.law μ C.1) := by
  simp only [DominatedRawRow.law_event]
  change Continuous ((fun p : Ev→ℝ≥0∞ => p C) ∘ Subtype.val)
  exact (continuous_apply C).comp continuous_subtype_val

theorem DominatedRawRow.continuous_event_real (C : Ev) :
    Continuous (fun v : DominatedRawRow μ => (v.law μ).real C.1) :=
  ENNReal.continuousOn_toReal.comp_continuous (DominatedRawRow.continuous_event μ C)
    (fun _ => measure_ne_top _ _)

#print axioms dominatedRawEventTable_isClosed
#print axioms dominatedRawRow_exists_measure
#print axioms DominatedRawRow.continuous_event_real
end RawCompact
theorem dominated_net_lintegral_toReal_tendsto {K J : Type*} [MeasurableSpace K]
    (ν : Measure K) [IsFiniteMeasure ν] (l : Filter J)
    (a : J→Measure K) (b : Measure K) (ha : ∀ n, a n≤ν) (hb : b≤ν)
    (h : ∀ C, MeasurableSet C → Tendsto (fun n => (a n).real C) l (𝓝 (b.real C)))
    (f : K→ℝ≥0∞) (hf : Measurable f) (hfB : ∀ x, f x≤1) :
    Tendsto (fun n => (∫⁻ x,f x ∂a n).toReal) l (𝓝 (∫⁻ x,f x ∂b).toReal) := by
  letI (n : J) : IsFiniteMeasure (a n) := isFiniteMeasure_of_le _ (ha n)
  letI : IsFiniteMeasure b := isFiniteMeasure_of_le _ hb
  let g := SimpleFunc.eapprox f
  have hG (n : ℕ) : ⇑(g n)≤f := fun x => by
    rw [← SimpleFunc.iSup_eapprox_apply hf x]
    exact le_iSup (fun n => SimpleFunc.eapprox f n x) n
  have hFin (q : Measure K) [IsFiniteMeasure q] : (∫⁻ x,f x ∂q)≠∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top q univ)
    simpa using (lintegral_mono (μ := q) hfB)
  have hFinG (q : Measure K) [IsFiniteMeasure q] (j : ℕ) :
      (∫⁻ x,g j x ∂q)≠∞ := ne_top_of_le_ne_top (hFin q) (lintegral_mono (hG j))
  have ht' (C : Set K) (hC : MeasurableSet C) :
      Tendsto (fun n => a n C) l (𝓝 (b C)) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h C hC)
    simpa only [Function.comp_def,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
  have hg (j : ℕ) :
      Tendsto (fun n => (∫⁻ x,g j x ∂a n).toReal) l (𝓝 (∫⁻ x,g j x ∂b).toReal) := by
    apply (ENNReal.tendsto_toReal (hFinG b j)).comp
    have he (q : Measure K) : (∫⁻ x,g j x ∂q)=
        ∑ v∈(g j).range,v*q ((g j) ⁻¹' {v}) :=
      (g j).lintegral_eq_lintegral q
    have hs : (fun n => ∫⁻ x,g j x ∂a n)=(fun n => ∑ v∈(g j).range,v*a n ((g j) ⁻¹' {v})) :=
      funext fun n => he (a n)
    rw [hs,he b]
    apply tendsto_finsetSum
    intro v hv
    have h_v : v ≠ ∞ := by
      obtain ⟨x,hx⟩ := SimpleFunc.mem_range.mp hv
      rw [← hx]
      exact ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞)≠∞) ((hG j x).trans (hfB x))
    exact ENNReal.Tendsto.const_mul (ht' _ ((g j).measurableSet_preimage _)) (Or.inr h_v)
  have hGmono : Monotone (fun n => (g n).lintegral ν) :=
    fun a b hab => SimpleFunc.lintegral_mono (SimpleFunc.monotone_eapprox f hab) le_rfl
  have hLim := tendsto_atTop_iSup hGmono
  rw [← lintegral_eq_iSup_eapprox_lintegral hf] at hLim
  have hR := (ENNReal.tendsto_toReal (hFin ν)).comp hLim
  have hR' : Tendsto (fun n => (∫⁻ x,g n x ∂ν).toReal) atTop (𝓝 (∫⁻ x,f x ∂ν).toReal) := by
    simpa only [Function.comp_def,(g _).lintegral_eq_lintegral] using hR
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hR' (ε/3) (by linarith)).exists
  rw [Real.dist_eq] at hj
  have hBound (q : Measure K) [IsFiniteMeasure q] (hq : q≤ν) :
      |(∫⁻ x,f x ∂q).toReal-(∫⁻ x,g j x ∂q).toReal| < ε/3 := by
    have hres (r : Measure K) [IsFiniteMeasure r] :
        (∫⁻ x,(f x-g j x) ∂r).toReal =
          (∫⁻ x,f x ∂r).toReal-(∫⁻ x,g j x ∂r).toReal := by
      rw [lintegral_sub (g j).measurable (hFinG r j) (Eventually.of_forall (hG j)),
        ENNReal.toReal_sub_of_le (lintegral_mono (hG j)) (hFin r)]
    have hM : (∫⁻ x,(f x-g j x) ∂q).toReal≤(∫⁻ x,(f x-g j x) ∂ν).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top (hFin ν) (lintegral_mono (fun _ => tsub_le_self)))
        (lintegral_mono' hq le_rfl)
    rw [hres q,hres ν] at hM
    have hle := ENNReal.toReal_mono (hFin q) (lintegral_mono (hG j) :
      (∫⁻ x,g j x ∂q)≤∫⁻ x,f x ∂q)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [neg_abs_le ((∫⁻ x,g j x ∂ν).toReal-(∫⁻ x,f x ∂ν).toReal)]
  filter_upwards [Metric.tendsto_nhds.mp (hg j) (ε/3) (by linarith)] with n hn
  have h1 := hBound (a n) (ha n)
  have h2 := hBound b hb
  rw [← Real.dist_eq] at h1 h2
  have hd := dist_triangle4 ((∫⁻ x,f x ∂a n).toReal) ((∫⁻ x,g j x ∂a n).toReal)
    ((∫⁻ x,g j x ∂b).toReal) ((∫⁻ x,f x ∂b).toReal)
  rw [dist_comm ((∫⁻ x,g j x ∂b).toReal) ((∫⁻ x,f x ∂b).toReal)] at hd
  linarith


section Evaluation
variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- Every bounded measurable moment is continuous on the fixed
domination box even on an arbitrary measurable base. -/
theorem DominatedRawRow.continuous_integral_nonnegative (f : X→ℝ≥0∞)
    (hf : Measurable f) (hfB : ∀ x, f x≤1) :
    Continuous (fun v : DominatedRawRow μ => (∫⁻ x, f x ∂(v.law μ)).toReal) := by
  rw [continuous_iff_continuousAt]
  intro v
  exact dominated_net_lintegral_toReal_tendsto μ (𝓝 v) (DominatedRawRow.law μ) (v.law μ)
    (DominatedRawRow.law_le μ) (v.law_le μ)
    (fun C hC => (DominatedRawRow.continuous_event_real μ ⟨C,hC⟩).continuousAt)
    f hf hfB

#print axioms DominatedRawRow.continuous_integral_nonnegative
end Evaluation

section RowCompact
variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]
variable {n : ℕ→ℕ}
variable (t : (i : ℕ) → Fin (n i) → X→ℝ≥0∞)
variable (ht : ∀ i j, Measurable (t i j))
variable (htB : ∀ i j x, t i j x≤1)
variable (r₀ : ℕ→Measure X) (hs : Measure.sum r₀=μ)

def rowMomentRead (g : X→ℝ≥0∞) (ρ : Measure X) : ℝ :=
  (∫⁻ x, g x ∂ρ).toReal

def RowMomentEquations (r s : ℕ→Measure X) : Prop :=
  (∀ i, (r i).real univ=(s i).real univ) ∧
  (∀ i j, rowMomentRead (t i j) (r i)=rowMomentRead (t i j) (s i))

def rowQuotaBox : Set (ℕ→DominatedRawRow μ) :=
  {v | Measure.sum (fun i => (v i).law μ)=μ ∧
    RowMomentEquations t (fun i => (v i).law μ) r₀}

include ht htB hs in
theorem rowQuotaBox_closed : IsClosed (rowQuotaBox μ t r₀) := by
  let K := rowQuotaBox μ t r₀
  let L : Set (ℕ→DominatedRawRow μ) :=
    {v | ∀ (s : Finset ℕ) (C : OriginalMeasureEvent X),
      (∑ i∈s, (v i).law μ C.1)≤μ C.1}
  let M : Set (ℕ→DominatedRawRow μ) :=
    {v | ∀ i, ((v i).law μ).real univ=(r₀ i).real univ}
  let R : Set (ℕ→DominatedRawRow μ) :=
    {v | ∀ (i : ℕ) (j : Fin (n i)), rowMomentRead (t i j) ((v i).law μ)=rowMomentRead (t i j) (r₀ i)}
  have he : K = (L∩M)∩R := by
    ext v
    change (Measure.sum (fun i => (v i).law μ)=μ ∧
      RowMomentEquations t (fun i => (v i).law μ) r₀) ↔ (v∈L ∧ v∈M)∧v∈R
    constructor
    · rintro ⟨hv,hm,hr⟩
      exact ⟨⟨fun s C => (ENNReal.sum_le_tsum s).trans_eq
        ((Measure.sum_apply _ C.2).symm.trans (congrArg (fun a : Measure X => a C.1) hv)),hm⟩,hr⟩
    · rintro ⟨⟨hL,hM⟩,hR⟩
      have hLe : Measure.sum (fun i => (v i).law μ) ≤ μ := by
        apply Measure.le_iff.mpr
        intro C hC
        rw [Measure.sum_apply _ hC,ENNReal.tsum_eq_iSup_sum]
        exact iSup_le (fun s => hL s ⟨C,hC⟩)
      letI : IsFiniteMeasure (Measure.sum (fun i => (v i).law μ)) := isFiniteMeasure_of_le _ hLe
      refine ⟨Measure.eq_of_le_of_measure_univ_eq hLe ?_,hM,hR⟩
      rw [Measure.sum_apply _ MeasurableSet.univ]
      refine Eq.trans ?_ (congrArg (fun q : Measure X => q univ) hs)
      rw [Measure.sum_apply _ MeasurableSet.univ]
      congr 1
      funext i
      letI : IsFiniteMeasure (r₀ i) := isFiniteMeasure_of_le _ ((Measure.le_sum r₀ i).trans_eq hs)
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (hM i)
  change IsClosed K
  rw [he]
  have hL : IsClosed L := by
    rw [show L = ⋂ s : Finset ℕ, ⋂ C : OriginalMeasureEvent X,
      {v : ℕ→DominatedRawRow μ | (∑ i∈s,(v i).law μ C.1)≤μ C.1} by
        ext v; simp [L]]
    exact isClosed_iInter fun s => isClosed_iInter fun C =>
      isClosed_le (continuous_finsetSum s (fun i _ =>
        (DominatedRawRow.continuous_event μ ⟨C.1,C.2⟩).comp (continuous_apply i))) continuous_const
  have hM : IsClosed M := by
    rw [show M = ⋂ i : ℕ, {v : ℕ→DominatedRawRow μ | ((v i).law μ).real univ=(r₀ i).real univ} by
      ext v; simp [M]]
    exact isClosed_iInter fun i => isClosed_eq
      ((DominatedRawRow.continuous_event_real μ ⟨univ,MeasurableSet.univ⟩).comp (continuous_apply i))
      continuous_const
  have hR : IsClosed R := by
    rw [show R = ⋂ i : ℕ, ⋂ j : Fin (n i), {v : ℕ→DominatedRawRow μ |
      rowMomentRead (t i j) ((v i).law μ)=rowMomentRead (t i j) (r₀ i)} by ext v; simp [R]]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
      ((DominatedRawRow.continuous_integral_nonnegative μ (t i j) (ht i j) (htB i j)).comp
        (continuous_apply i)) continuous_const
  exact (hL.inter hM).inter hR

include ht htB hs in
theorem rowQuotaBox_extreme :
    ∃ r : ℕ→Measure X, Measure.sum r=μ ∧ RowMomentEquations t r r₀ ∧
      ∀ a b : ℕ→Measure X, Measure.sum a=μ → Measure.sum b=μ →
        RowMomentEquations t a r₀ → RowMomentEquations t b r₀ →
        (∀ i, a i+b i=r i+r i) → a=r ∧ b=r := by
  let box (r : ℕ→Measure X) (h : Measure.sum r=μ) : ℕ→DominatedRawRow μ :=
    fun i => dominatedRawRow_of_law μ (r i) ((Measure.le_sum r i).trans_eq h)
  have hBox (r : ℕ→Measure X) (h : Measure.sum r=μ) :
      (fun i => (box r h i).law μ)=r :=
    funext (fun i => dominatedRawRow_of_law_exact μ (r i) ((Measure.le_sum r i).trans_eq h))
  have hS : IsCompact (rowQuotaBox μ t r₀) := (rowQuotaBox_closed μ t ht htB r₀ hs).isCompact
  have hN : (rowQuotaBox μ t r₀).Nonempty := by
    refine ⟨box r₀ hs,?_⟩
    change Measure.sum (fun i => (box r₀ hs i).law μ)=μ ∧
      RowMomentEquations t (fun i => (box r₀ hs i).law μ) r₀
    rw [hBox r₀ hs]
    exact ⟨hs,fun _ => rfl,fun _ _ => rfl⟩
  let f (q : ℕ × OriginalMeasureEvent X) (v : ℕ→DominatedRawRow μ) :=
    ((v q.1).law μ).real q.2.1
  let H (a b r : ℕ→DominatedRawRow μ) :=
    ∀ i, (a i).law μ+(b i).law μ=(r i).law μ+(r i).law μ
  have hSep (a b : ℕ→DominatedRawRow μ) (h : ∀ q, f q a=f q b) : a=b := by
    funext i
    apply DominatedRawRow.law_injective μ
    apply Measure.ext
    intro C hC
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h ⟨i,C,hC⟩)
  have hm {a b r : ℕ→DominatedRawRow μ} (h : H a b r) (q : ℕ × OriginalMeasureEvent X) :
      f q a+f q b=f q r+f q r := by
    change ((a q.1).law μ).real q.2.1 + ((b q.1).law μ).real q.2.1 =
      ((r q.1).law μ).real q.2.1 + ((r q.1).law μ).real q.2.1
    rw [← measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _), h q.1]
  obtain ⟨v,hv,hExt⟩ := compact_coordinate_midpoint_extreme _ hS hN f
      (fun q => (DominatedRawRow.continuous_event_real μ ⟨q.2.1,q.2.2⟩).comp (continuous_apply q.1))
      (fun a _ b _ h => hSep a b h) H hm
  let r := fun i => (v i).law μ
  refine ⟨r,hv.1,hv.2,fun a b hA hB hAM hBM hMid => ?_⟩
  have ha : box a hA∈rowQuotaBox μ t r₀ := by
    change Measure.sum (fun i => (box a hA i).law μ)=μ ∧
      RowMomentEquations t (fun i => (box a hA i).law μ) r₀
    rw [hBox a hA]
    exact ⟨hA,hAM⟩
  have hb : box b hB∈rowQuotaBox μ t r₀ := by
    change Measure.sum (fun i => (box b hB i).law μ)=μ ∧
      RowMomentEquations t (fun i => (box b hB i).law μ) r₀
    rw [hBox b hB]
    exact ⟨hB,hBM⟩
  have hh : H (box a hA) (box b hB) v := by
    intro i
    change (fun j => (box a hA j).law μ) i+(fun j => (box b hB j).law μ) i=r i+r i
    rw [hBox a hA,hBox b hB,hMid i]
  obtain ⟨eA,eB⟩ := hExt _ ha _ hb hh
  exact ⟨(hBox a hA).symm.trans (congrArg (fun z : ℕ→DominatedRawRow μ => fun i => (z i).law μ) eA),
    (hBox b hB).symm.trans (congrArg (fun z : ℕ→DominatedRawRow μ => fun i => (z i).law μ) eB)⟩

#print axioms rowQuotaBox_extreme
end RowCompact

section NonatomicOverlap
variable {X : Type*} [MeasurableSpace X]
variable {μ γ : Measure X} [IsFiniteMeasure μ]

/-- Diffuseness is inherited by sublaws on the arbitrary base itself,
by removing the essential union of all null sets for the sublaw. -/
theorem EventAtomlessOn.of_measure_le (hμ : EventAtomlessOn μ (univ : Set X))
    (hγ : γ≤μ) : EventAtomlessOn γ (univ : Set X) := by
  let A := {C : Set X // MeasurableSet C ∧ γ C=0}
  obtain ⟨J,hJ,hCover⟩ := finiteMeasure_countable_essential_cover μ
    (fun C : A => C.1) (fun C => C.2.1)
  letI : Countable J := hJ.to_subtype
  let N := ⋃ C : J, (C.1 : A).1
  have hn : MeasurableSet N := MeasurableSet.iUnion (fun C : J => (C.1 : A).2.1)
  have hγN : γ N = 0 := measure_iUnion_null fun C : J => (C.1 : A).2.2
  have hP (D : Set X) (hm : MeasurableSet D) (hD : Disjoint D N) (hd : 0<μ D) : 0<γ D := by
    by_contra! h
    have hv := hCover (⟨D,hm,nonpos_iff_eq_zero.mp h⟩ : A)
    have he : D\N=D := Set.ext fun x => ⟨And.left,fun hx => ⟨hx,fun hN => disjoint_left.mp hD hx hN⟩⟩
    exact hd.ne' (he ▸ hv)
  intro C _ hC hCp
  have he : γ (C\N) = γ C := by
    rw [← measure_sdiff_add_inter C hn,
      measure_mono_null inter_subset_right hγN,add_zero]
  have hm := hC.diff hn
  have hp : 0<μ (C\N) := (he.symm ▸ hCp : 0<γ (C\N)).trans_le (hγ _)
  obtain ⟨D,hDC,hD,hDp,hRest⟩ := hμ (C\N) (subset_univ _) hm hp
  have hs : Disjoint (C\N) N := disjoint_sdiff_left
  refine ⟨D,hDC.trans sdiff_subset,hD,
    hP D hD (hs.mono_left hDC) hDp,
    (hP ((C\N)\D) (hm.diff hD) (hs.mono_left sdiff_subset) hRest).trans_le
      (measure_mono (sdiff_subset_sdiff_left sdiff_subset))⟩

/-- On a nonzero nonatomic finite law one can take any prescribed
positive finite number of disjoint positive restrictions. -/
theorem EventAtomlessOn.positive_restrictions {K : Type*} [Fintype K] [Nonempty K]
    [IsFiniteMeasure γ] (h : EventAtomlessOn γ (univ : Set X))
    (h0 : γ ≠ 0) :
    ∃ C : MeasureCellPartition (univ : Set X) K, ∀ k, γ (C.cells k)>0 := by
  let a := γ univ / (Fintype.card K : ℝ≥0∞)
  have ha : ∑ k : K, (fun _ => a) k=γ univ := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact ENNReal.mul_div_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)
  obtain ⟨C,hC⟩ := h.indexed_partition MeasurableSet.univ K (fun _ => a) ha
  refine ⟨C,fun k => (hC k).symm ▸ ?_⟩
  exact ENNReal.div_pos (fun e => h0 (Measure.measure_univ_eq_zero.mp e)) (by simp)

#print axioms EventAtomlessOn.of_measure_le
#print axioms EventAtomlessOn.positive_restrictions
end NonatomicOverlap

section BalancedOverlap
variable {X : Type*} [MeasurableSpace X]

theorem finite_tests_dependence {K : Type*} [Fintype K]
    (v : Fin (Fintype.card K+1)→K→ℝ) :
    ∃ a : Fin (Fintype.card K+1)→ℝ,
      (∃ i, a i≠0) ∧ (∀ i, |a i|≤1) ∧ ∀ k, ∑ i, a i*v i k=0 := by
  classical
  have hn : ¬ LinearIndependent ℝ v := by
    intro h
    have hK := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hK
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨d,hv,i,hi⟩ := hn
  let B : ℝ := 1+∑ i, |d i|
  have hB : 0<B := by
    have hb : 0≤∑ i, |d i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    change 0<1+∑ i, |d i|
    linarith
  let a (i : Fin (Fintype.card K+1)) := B⁻¹*d i
  refine ⟨a,⟨i,mul_ne_zero (inv_ne_zero hB.ne') hi⟩,?_,?_⟩
  · intro i
    have hd : |d i|≤∑ i,|d i| := Finset.single_le_sum (fun j _ => abs_nonneg (d j)) (Finset.mem_univ i)
    change |B⁻¹*d i|≤1
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hB.le),← div_eq_inv_mul,div_le_one hB]
    change |d i|≤1+∑ i,|d i|
    linarith
  · intro k
    have hw := congrFun hv k
    have hw' : ∑ i, d i*v i k=0 := by simpa [Finset.sum_apply,Pi.smul_apply] using hw
    simp only [a,mul_assoc,← Finset.mul_sum,hw',mul_zero]

theorem sum_restriction_smul_le {I : Type*} [Fintype I]
    (γ : Measure X) (C : MeasureCellPartition (univ : Set X) I)
    (w : I→ℝ≥0∞) (hw : ∀ i, w i≤1) :
    (∑ i, w i • γ.restrict (C.cells i))≤γ := by
  classical
  have hJ : (∑ i, γ.restrict (C.cells i))=γ := by
    rw [← Measure.sum_fintype,← Measure.restrict_iUnion C.disjoint C.measurable,C.cover,Measure.restrict_univ]
  calc
    _ ≤ ∑ i, γ.restrict (C.cells i) := ?_
    _ = γ := hJ
  apply Finset.sum_le_sum
  intro i _
  apply Measure.le_iff.mpr
  intro D _
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left' (hw i)

theorem rowMomentRead_sum_smul {I : Type*} [Fintype I]
    (ρ : I→Measure X) [∀ i, IsFiniteMeasure (ρ i)]
    (w : I→ℝ≥0∞) (hw : ∀ i,w i≠∞) (g : X→ℝ≥0∞) (hg : ∀ x,g x≤1) :
    rowMomentRead g (∑ i, w i • ρ i)=∑ i, (w i).toReal*rowMomentRead g (ρ i) := by
  have hfin (i : I) : (∫⁻ x,g x ∂ρ i)≠∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top (ρ i) univ)
    simpa using (lintegral_mono (μ:=ρ i) hg)
  unfold rowMomentRead
  rw [lintegral_finsetSum_measure,ENNReal.toReal_sum
    (fun i _ => by rw [lintegral_smul_measure,smul_eq_mul]; exact ENNReal.mul_ne_top (hw i) (hfin i))]
  simp only [lintegral_smul_measure,smul_eq_mul,ENNReal.toReal_mul]

/-- A nonzero finite diffuse overlap supports two different sublaws
with identical moments for any fixed finite test panel. -/
theorem diffuse_overlap_balanced_pair {K : Type*} [Fintype K]
    (γ : Measure X) [IsFiniteMeasure γ]
    (hAtom : EventAtomlessOn γ (univ : Set X)) (h0 : γ≠0)
    (f : K→X→ℝ≥0∞) (hf : ∀ k x, f k x≤1) :
    ∃ τ σ : Measure X, τ≤γ ∧ σ≤γ ∧ τ≠σ ∧
      ∀ k, rowMomentRead (f k) τ=rowMomentRead (f k) σ := by
  classical
  let I := Fin (Fintype.card K+1)
  obtain ⟨C,hC⟩ := hAtom.positive_restrictions (K:=I) h0
  let ρ (i : I) := γ.restrict (C.cells i)
  letI (i : I) : IsFiniteMeasure (ρ i) := isFiniteMeasure_of_le _ Measure.restrict_le_self
  let v (i : I) (k : K) := rowMomentRead (f k) (ρ i)
  obtain ⟨a,⟨j,hj⟩,ha,hA⟩ := finite_tests_dependence v
  let p (i : I) := ENNReal.ofReal (a i)
  let q (i : I) := ENNReal.ofReal (-a i)
  have hp (i : I) : p i≤1 := ENNReal.ofReal_le_one.mpr ((le_abs_self _).trans (ha i))
  have hq (i : I) : q i≤1 := ENNReal.ofReal_le_one.mpr ((neg_le_abs _).trans (ha i))
  let τ := ∑ i, p i • ρ i
  let σ := ∑ i, q i • ρ i
  have hl (w : I→ℝ≥0∞) :
      (∑ i, w i • ρ i) (C.cells j)=w j * γ (C.cells j) := by
    rw [← Measure.sum_fintype,Measure.sum_apply _ (C.measurable j),tsum_fintype]
    rw [Finset.sum_eq_single j]
    · rw [Measure.smul_apply,smul_eq_mul,show ρ j (C.cells j)=γ (C.cells j) from Measure.restrict_apply_self γ (C.cells j)]
    · intro i _ hij
      rw [Measure.smul_apply,smul_eq_mul,show ρ i=γ.restrict (C.cells i) from rfl,
        Measure.restrict_apply (C.measurable j),
        disjoint_iff_inter_eq_empty.mp (C.disjoint hij.symm),measure_empty,mul_zero]
    · simp
  refine ⟨τ,σ,sum_restriction_smul_le γ C p hp,sum_restriction_smul_le γ C q hq,
    fun h => ?_,fun k => ?_⟩
  · have e := congrArg (fun η : Measure X => η (C.cells j)) h
    change (∑ i, p i • ρ i) (C.cells j)=(∑ i, q i • ρ i) (C.cells j) at e
    rw [hl p,hl q] at e
    have hj' : p j=q j := ENNReal.mul_left_inj (hC j).ne' (measure_ne_top _ _) |>.mp e
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · have he : p j=0 := ENNReal.ofReal_eq_zero.mpr hneg.le
      have hh : 0<q j := ENNReal.ofReal_pos.mpr (neg_pos.mpr hneg)
      exact hh.ne' (hj'.symm.trans he)
    · have he : q j=0 := ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hpos.le)
      have hh : 0<p j := ENNReal.ofReal_pos.mpr hpos
      exact hh.ne' (hj'.trans he)
  · change rowMomentRead (f k) (∑ i, p i • ρ i)=rowMomentRead (f k) (∑ i, q i • ρ i)
    rw [rowMomentRead_sum_smul ρ p (fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hp i)) _ (hf k),
      rowMomentRead_sum_smul ρ q (fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hq i)) _ (hf k)]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    convert hA k using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul]
    change ((p i).toReal-(q i).toReal)*v i k=a i*v i k
    congr 1
    by_cases h : 0≤a i
    · simp [p,q,ENNReal.toReal_ofReal h,ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
    · have hn : a i≤0 := le_of_not_ge h
      have hp' : 0≤ -a i := neg_nonneg.mpr hn
      simp [p,q,ENNReal.toReal_ofReal hp',ENNReal.ofReal_eq_zero.mpr hn]

#print axioms finite_tests_dependence
#print axioms diffuse_overlap_balanced_pair
end BalancedOverlap

section PureRows
variable {X : Type*} [MeasurableSpace X]

def quotaSwapRows (r : ℕ → Measure X) (i j : ℕ) (a b : Measure X) (n : ℕ) : Measure X :=
  if n = i then a else if n = j then b else r n

lemma sum_quotaSwapRows (r : ℕ → Measure X) (i j : ℕ) (hij : i ≠ j)
    (a b : Measure X) (he : a+b = r i+r j) :
    Measure.sum (quotaSwapRows r i j a b) = Measure.sum r := by
  let s : Finset ℕ := {i,j}
  rw [← Measure.sum_add_sum_compl (s : Set ℕ) (quotaSwapRows r i j a b),
    ← Measure.sum_add_sum_compl (s : Set ℕ) r]
  have hL : (∑ n ∈ s, quotaSwapRows r i j a b n) = ∑ n ∈ s, r n := by
    simpa [s,quotaSwapRows,hij,hij.symm,Finset.sum_pair] using he
  have hR : (Measure.sum fun n : ↑((s : Set ℕ)ᶜ) => quotaSwapRows r i j a b n) =
      Measure.sum fun n : ↑((s : Set ℕ)ᶜ) => r n := by
    congr 1
    funext n
    have hn : ¬ n.1 = i ∧ ¬ n.1 = j := by simpa [s,Set.mem_compl_iff] using n.2
    simp [quotaSwapRows,hn.1,hn.2]
  have hh : (Measure.sum fun n : s => quotaSwapRows r i j a b n) =
      Measure.sum fun n : s => r n :=
    (Measure.sum_coe_finset s _).trans (hL.trans (Measure.sum_coe_finset s _).symm)
  exact congrArg₂ (· + ·) hh hR

lemma quotaSwap_same_mass (a τ σ : Measure X) [IsFiniteMeasure τ]
    (hτ : τ ≤ a) (h : τ univ = σ univ) :
    (a-τ+σ) univ = a univ := by
  rw [Measure.add_apply,← h,Measure.sub_apply MeasurableSet.univ hτ,tsub_add_cancel_of_le (hτ _)]

lemma quotaSwap_zero_support (a τ σ : Measure X) [IsFiniteMeasure τ]
    (hτ : τ ≤ a) (hσ : σ ≤ a) {B : Set X} (hB : MeasurableSet B)
    (h : a B = 0) : (a-τ+σ) B = 0 := by
  have hz : σ B = 0 := le_antisymm ((hσ B).trans_eq h) bot_le
  rw [Measure.add_apply,Measure.sub_apply hB hτ,h,hz,zero_tsub,zero_add]

lemma quotaSwap_pair_sum (a b τ σ : Measure X) [IsFiniteMeasure τ] [IsFiniteMeasure σ]
    (hτ : τ ≤ a) (hσ : σ ≤ b) : (a-τ+σ)+(b-σ+τ) = a+b := by
  calc
    _ = (a-τ+τ)+(b-σ+σ) := by ac_rfl
    _ = _ := by rw [Measure.sub_add_cancel_of_le hτ,Measure.sub_add_cancel_of_le hσ]

lemma quotaSwap_nontrivial (a τ σ : Measure X) [IsFiniteMeasure a]
    [IsFiniteMeasure τ] (hτ : τ ≤ a) (hne : τ ≠ σ) : a-τ+σ ≠ a := by
  intro h
  have he : σ + (a-τ) = τ + (a-τ) := by
    rw [add_comm σ, h, add_comm τ, Measure.sub_add_cancel_of_le hτ]
  let hFin : IsFiniteMeasure (a-τ) := isFiniteMeasure_of_le _ Measure.sub_le
  exact hne ((Measure.add_left_inj _ _ _).mp he).symm



theorem quotaSwap_same_moment (a τ σ : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure τ]
    [IsFiniteMeasure σ] {g : X→ℝ≥0∞} (hg : ∀ x,g x≤1)
    (hτ : τ≤a) (hEq : rowMomentRead g τ=rowMomentRead g σ) :
    rowMomentRead g (a-τ+σ)=rowMomentRead g a := by
  have fin (ρ : Measure X) [IsFiniteMeasure ρ] : (∫⁻ x,g x ∂ρ)≠∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top ρ univ)
    simpa using (lintegral_mono (μ:=ρ) hg)
  have hEq' := (ENNReal.toReal_eq_toReal_iff' (fin τ) (fin σ)).mp hEq
  unfold rowMomentRead
  rw [lintegral_add_measure,← hEq',← lintegral_add_measure,Measure.sub_add_cancel_of_le hτ]

theorem countable_moment_rows_pure (μ : Measure X) [IsFiniteMeasure μ]
    (hAtom : EventAtomlessOn μ (univ : Set X)) {n : ℕ→ℕ}
    (g : (i : ℕ) → Fin (n i) → X→ℝ≥0∞)
    (hg : ∀ i k, Measurable (g i k)) (hgB : ∀ i k x,g i k x≤1)
    (r₀ : ℕ→Measure X) (hs : Measure.sum r₀=μ) :
    ∃ r : ℕ→Measure X, Measure.sum r=μ ∧ RowMomentEquations g r r₀ ∧
        Pairwise (fun i j => r i ⟂ₘ r j) := by
  classical
  obtain ⟨r,hr,hEq,hExtreme⟩ := rowQuotaBox_extreme μ g hg hgB r₀ hs
  refine ⟨r,hr,hEq,fun i j hij => ?_⟩
  change r i ⟂ₘ r j
  rw [Measure.mutuallySingular_iff_disjoint,disjoint_iff]
  by_contra hγ0
  let γ := r i ⊓ r j
  have hri (m : ℕ) : r m≤μ := (Measure.le_sum r m).trans_eq hr
  have hγ : γ≤μ := inf_le_left.trans (hri i)
  letI (m : ℕ) : IsFiniteMeasure (r m) := isFiniteMeasure_of_le _ (hri m)
  letI : IsFiniteMeasure γ := isFiniteMeasure_of_le _ hγ
  let d : Unit ⊕ (Fin (n i) ⊕ Fin (n j))→X→ℝ≥0∞ :=
    Sum.elim (fun _ _ => 1) (Sum.elim (g i) (g j))
  have hd (k : Unit ⊕ (Fin (n i) ⊕ Fin (n j))) (x : X) : d k x≤1 := by
    rcases k with k | k
    · simp [d]
    · rcases k with k | k
      · exact hgB i k x
      · exact hgB j k x
  obtain ⟨τ,σ,hτ,hσ,hne,hm⟩ := diffuse_overlap_balanced_pair γ
    (hAtom.of_measure_le hγ) hγ0 d hd
  letI : IsFiniteMeasure τ := isFiniteMeasure_of_le _ (hτ.trans hγ)
  letI : IsFiniteMeasure σ := isFiniteMeasure_of_le _ (hσ.trans hγ)
  have hmass : τ univ=σ univ := by
    have e := hm (Sum.inl ())
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top τ _) (measure_ne_top σ _)).mp
    simpa [d,rowMomentRead] using e
  have hτi : τ≤r i := hτ.trans inf_le_left
  have hτj : τ≤r j := hτ.trans inf_le_right
  have hσi : σ≤r i := hσ.trans inf_le_left
  have hσj : σ≤r j := hσ.trans inf_le_right
  let x := quotaSwapRows r i j (r i-τ+σ) (r j-σ+τ)
  let y := quotaSwapRows r i j (r i-σ+τ) (r j-τ+σ)
  have hx : Measure.sum x=μ := (sum_quotaSwapRows r i j hij _ _
    (quotaSwap_pair_sum _ _ _ _ hτi hσj)).trans hr
  have hy : Measure.sum y=μ := (sum_quotaSwapRows r i j hij _ _
    (quotaSwap_pair_sum _ _ _ _ hσi hτj)).trans hr
  have hBothM (k : ℕ) : (x k).real univ=(r k).real univ ∧ (y k).real univ=(r k).real univ := by
    suffices h : x k univ=r k univ ∧ y k univ=r k univ from
      ⟨congrArg ENNReal.toReal h.1,congrArg ENNReal.toReal h.2⟩
    by_cases hi : k=i
    · subst k
      constructor
      · simpa [x,quotaSwapRows] using quotaSwap_same_mass _ _ _ hτi hmass
      · simpa [y,quotaSwapRows] using quotaSwap_same_mass _ _ _ hσi hmass.symm
    · by_cases hj : k=j
      · subst k
        constructor
        · simpa [x,quotaSwapRows,hi] using quotaSwap_same_mass _ _ _ hσj hmass.symm
        · simpa [y,quotaSwapRows,hi] using quotaSwap_same_mass _ _ _ hτj hmass
      · simp [x,y,quotaSwapRows,hi,hj]
  have hBothQ (k : ℕ) (l : Fin (n k)) :
      rowMomentRead (g k l) (x k)=rowMomentRead (g k l) (r k) ∧
      rowMomentRead (g k l) (y k)=rowMomentRead (g k l) (r k) := by
    by_cases hi : k=i
    · subst k
      have he := hm (Sum.inr (Sum.inl l))
      exact ⟨by simpa [x,quotaSwapRows] using
        quotaSwap_same_moment _ _ _ (hgB i l) hτi he,
        by simpa [y,quotaSwapRows] using quotaSwap_same_moment _ _ _ (hgB i l) hσi he.symm⟩
    · by_cases hj : k=j
      · subst k
        have he := hm (Sum.inr (Sum.inr l))
        exact ⟨by simpa [x,quotaSwapRows,hi] using
          quotaSwap_same_moment _ _ _ (hgB j l) hσj he.symm,
          by simpa [y,quotaSwapRows,hi] using quotaSwap_same_moment _ _ _ (hgB j l) hτj he⟩
      · simp [x,y,quotaSwapRows,hi,hj]
  have hmid (k : ℕ) : x k+y k=r k+r k := by
    by_cases hi : k=i
    · subst k
      simpa [x,y,quotaSwapRows] using quotaSwap_pair_sum _ _ _ _ hτi hσi
    · by_cases hj : k=j
      · subst k
        simpa [x,y,quotaSwapRows,hi] using quotaSwap_pair_sum _ _ _ _ hσj hτj
      · simp [x,y,quotaSwapRows,hi,hj]
  have hxEq : RowMomentEquations g x r₀ :=
    ⟨fun k => (hBothM k).1.trans (hEq.1 k),fun k l => (hBothQ k l).1.trans (hEq.2 k l)⟩
  have hyEq : RowMomentEquations g y r₀ :=
    ⟨fun k => (hBothM k).2.trans (hEq.1 k),fun k l => (hBothQ k l).2.trans (hEq.2 k l)⟩
  have he := congrFun (hExtreme x y hx hy hxEq hyEq hmid).1 i
  exact quotaSwap_nontrivial _ _ _ hτi hne (by simpa [x,quotaSwapRows] using he)

#print axioms countable_moment_rows_pure
end PureRows

section ActualAllocation
variable {X : Type*} [MeasurableSpace X]

lemma moment_row_is_restriction (μ : Measure X) (r : ℕ → Measure X)
    (hsum : Measure.sum r = μ) (hd : Pairwise (fun i j => r i ⟂ₘ r j)) (i : ℕ) :
    ∃ B : Set X, MeasurableSet B ∧ r i = μ.restrict B := by
  classical
  let s : Finset ℕ := {i}
  let rem := Measure.sum (fun j : ↑((s : Set ℕ)ᶜ) => r j.1)
  have he : r i + rem = μ := by
    have h := Measure.sum_add_sum_compl (s : Set ℕ) r
    have h' : (Measure.sum fun j : s => r j.1) = r i :=
      (Measure.sum_coe_finset s r).trans (by simp [s])
    exact ((congrArg (fun a => a+rem) h').symm.trans h).trans hsum
  have hsing : r i ⟂ₘ rem := Measure.MutuallySingular.sum_right.2 fun j =>
    hd (fun he => by
      have hj : j.1 ≠ i := by simpa [s,Set.mem_compl_iff] using j.2
      exact hj he.symm)
  let B := hsing.nullSetᶜ
  have hB : MeasurableSet B := hsing.measurableSet_nullSet.compl
  have hr : (r i).restrict B = r i := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa only [B,Set.mem_compl_iff,not_not,Set.ofPred_mem_eq] using hsing.measure_nullSet
  refine ⟨B,hB,?_⟩
  rw [← he,Measure.restrict_add,hr,show rem.restrict B = 0 from hsing.restrict_compl_nullSet,
    add_zero]


/-- Actual simultaneous cuts for countably many labels with finitely
many bounded moments each: the published scalar assignment input,
without standard-Borel or uniform list-size assumptions. -/
theorem countable_actual_moment_assignment (μ : Measure X) [IsFiniteMeasure μ]
    (hAtom : EventAtomlessOn μ (univ : Set X)) {n : ℕ→ℕ}
    (g : (i : ℕ) → Fin (n i) → X→ℝ≥0∞)
    (hg : ∀ i k, Measurable (g i k)) (hgB : ∀ i k x,g i k x≤1)
    (r₀ : ℕ→Measure X) (hs : Measure.sum r₀=μ) :
    ∃ C : MeasureCellPartition (univ : Set X) ℕ,
      RowMomentEquations g (fun i => μ.restrict (C.cells i)) r₀ := by
  classical
  obtain ⟨r,hr,hEq,hd⟩ := countable_moment_rows_pure μ hAtom g hg hgB r₀ hs
  choose B hB hBr using fun i => moment_row_is_restriction μ r hr hd i
  let I (x : X) (i : ℕ) := x∈B i ∨ (i=0 ∧ x∉⋃ j, B j)
  have hI (i : ℕ) : MeasurableSet {x | I x i} := by
    by_cases hi : i=0
    · exact (hB i).union (MeasurableSet.iUnion hB).compl |>.congr (by
        ext x
        simp [I,hi])
    · simpa [I,hi] using hB i
  have hNon (x : X) : ∃ i, I x i := by
    by_cases h : x∈⋃ j,B j
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr ⟨rfl,h⟩⟩
  let L (x : X) := Nat.find (hNon x)
  have hL : Measurable L := Measurable.find (fun i => measurable_const (a:=i)) hI hNon
  let C : MeasureCellPartition (univ : Set X) ℕ :=
    ⟨fun i => L ⁻¹' {i},fun i => hL (measurableSet_singleton i),
      fun i j hij => disjoint_left.mpr fun x (hx : L x=i) (hy : L x=j) => hij (hx.symm.trans hy),
      by ext x; exact ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr ⟨L x,rfl⟩⟩⟩
  have hCover : ∀ᵐ u ∂μ, u∈⋃ j,B j := by
    rw [← hr,Measure.ae_sum_iff]
    intro j
    rw [hBr j]
    exact (ae_restrict_mem (hB j)).mono (fun x hx => mem_iUnion.mpr ⟨j,hx⟩)
  have hPair (i j : ℕ) (hij : i≠j) : μ (B i∩B j)=0 := by
    have hs' := (Measure.mutuallySingular_iff_disjoint).mp (hd hij)
    have hLe (k : ℕ) (hk : B i ∩ B j ⊆ B k) : μ.restrict (B i∩B j)≤r k := by
      rw [hBr k]
      exact Measure.restrict_mono hk le_rfl
    have he := le_inf (hLe i inter_subset_left) (hLe j inter_subset_right)
    rw [disjoint_iff.mp hs'] at he
    exact Measure.restrict_eq_zero.mp (le_bot_iff.mp he)
  have hDis : ∀ᵐ x ∂μ, ∀ i j, i≠j → x∈B i → x∉B j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i=j
    · exact Eventually.of_forall (fun _ h => False.elim (h hij))
    · have he : ∀ᵐ x ∂μ, x∉B i∩B j := ae_iff.mpr (by simpa using hPair i j hij)
      exact he.mono fun _ hx _ hi hj => hx ⟨hi,hj⟩
  have he (i : ℕ) : μ.restrict (C.cells i)=r i := by
    rw [hBr i]
    apply Measure.restrict_congr_set
    filter_upwards [hCover,hDis] with x hx hDx
    have hh : x∈B (L x) := (Nat.find_spec (hNon x)).resolve_right (fun h => h.2 hx)
    change (L x=i)=(x∈B i)
    apply propext
    exact ⟨fun h => h ▸ hh,fun h => by by_contra hn; exact hDx (L x) i hn hh h⟩
  exact ⟨C,(funext he).symm ▸ hEq⟩

#print axioms countable_actual_moment_assignment
end ActualAllocation

section SupportedAllocation
variable {X : Type*} [MeasurableSpace X]

theorem countable_supported_moment_assignment (μ : Measure X) [IsFiniteMeasure μ]
    (hAtom : EventAtomlessOn μ (univ : Set X)) {n : ℕ→ℕ}
    (g : (i : ℕ) → Fin (n i) → X→ℝ≥0∞)
    (hg : ∀ i k, Measurable (g i k)) (hgB : ∀ i k x,g i k x≤1)
    (A : ℕ→Set X) (hA : ∀ i, MeasurableSet (A i))
    (r₀ : ℕ→Measure X) (hs : Measure.sum r₀=μ) (hR : ∀ i,r₀ i (A i)ᶜ=0) :
    ∃ C : MeasureCellPartition (univ : Set X) ℕ,
      RowMomentEquations g (fun i => μ.restrict (C.cells i)) r₀ ∧
      ∀ i, μ (C.cells i \ A i)=0 := by
  let z (i : ℕ) : Fin (n i+1)→X→ℝ≥0∞ := Fin.cases ((A i)ᶜ.indicator 1) (g i)
  have hz (i : ℕ) (k : Fin (n i+1)) : Measurable (z i k) := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact measurable_const.indicator (hA i).compl
    · exact hg i j
  have hb (i : ℕ) (k : Fin (n i+1)) (x : X) : z i k x≤1 := by
    refine Fin.cases ?_ (fun j => ?_) k
    · change (A i)ᶜ.indicator 1 x≤(1:ℝ≥0∞)
      by_cases h : x∈(A i)ᶜ <;> simp [h]
    · exact hgB i j x
  obtain ⟨C,hC⟩ := countable_actual_moment_assignment μ hAtom z hz hb r₀ hs
  refine ⟨C,⟨hC.1,fun i k => hC.2 i k.succ⟩,fun i => ?_⟩
  have hh := hC.2 i 0
  change (∫⁻ x, (A i)ᶜ.indicator 1 x ∂(μ.restrict (C.cells i))).toReal =
    (∫⁻ x, (A i)ᶜ.indicator 1 x ∂(r₀ i)).toReal at hh
  rw [lintegral_indicator_one (hA i).compl,lintegral_indicator_one (hA i).compl,hR i,
    ENNReal.toReal_zero,ENNReal.toReal_eq_zero_iff] at hh
  have h0 := hh.resolve_right (measure_ne_top _ _)
  rw [Measure.restrict_apply (hA i).compl,inter_comm,← sdiff_eq] at h0
  exact h0

#print axioms countable_supported_moment_assignment
end SupportedAllocation
end
end InvariantsAndUniversality.MeasureGeometry
