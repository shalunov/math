module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.Archimedean.Basic
public import SharpRepairFrontierMaps
import all SharpRepairFrontierMaps

public section
namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function
open scoped MeasureTheory ENNReal Topology BigOperators Classical

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev TestedEvent (Ω : Type*) [MeasurableSpace Ω] := {A : Set Ω // MeasurableSet A}

def Subcharge (q : TestedEvent Ω→ℝ≥0∞) : Prop :=
  q ⟨∅,MeasurableSet.empty⟩=0 ∧
  ∀ (A B : TestedEvent Ω), Disjoint A.val B.val →
    q ⟨A.val∪B.val,A.property.union B.property⟩=q A+q B

/-- Finite additivity plus a genuine finite domination budget
recovers a countably additive submeasure on the original σ-field. -/
theorem dominatedSubcharge_reifies (P : Measure Ω) [IsFiniteMeasure P]
    (q : TestedEvent Ω→ℝ≥0∞) (hq : Subcharge q)
    (hBound : ∀ A : TestedEvent Ω, q A≤P A.val) :
    ∃ μ : Measure Ω, μ≤P ∧ ∀ A : TestedEvent Ω, μ A.val=q A := by
  classical
  have hAdd : ∀ ⦃A : ℕ → Set Ω⦄ (hA : ∀ n, MeasurableSet (A n)),
      Pairwise (Disjoint on A) →
      q ⟨⋃ n,A n,MeasurableSet.iUnion hA⟩ = ∑' n,q ⟨A n,hA n⟩ := by
    intro A hA hDis
    let head : ℕ → Set Ω := fun n => ⋃ i < n,A i
    let tail : ℕ → Set Ω := fun n => ⋃ i ≥ n,A i
    have hHead (n : ℕ) : MeasurableSet (head n) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hA i
    have hTail (n : ℕ) : MeasurableSet (tail n) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hA i
    have hd (n : ℕ) : Disjoint (head n) (tail n) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨hil,hix⟩ := mem_iUnion.mp hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      obtain ⟨hjl,hjx⟩ := mem_iUnion.mp hj
      exact (Set.disjoint_left.mp (hDis (ne_of_lt (hil.trans_le hjl)))) hix hjx
    have hHA (n : ℕ) : head n ∪ tail n = ⋃ i,A i := by
      ext x
      simp only [head,tail,mem_union,mem_iUnion,exists_prop]
      constructor
      · rintro (⟨i,_,hi⟩ | ⟨i,_,hi⟩) <;> exact ⟨i,hi⟩
      · rintro ⟨i,hi⟩
        rcases lt_or_ge i n with ht | ht
        · exact Or.inl ⟨i,ht,hi⟩
        · exact Or.inr ⟨i,ht,hi⟩
    have hSeq (n : ℕ) : q ⟨head n,hHead n⟩ = ∑ i ∈ Finset.range n,q ⟨A i,hA i⟩ := by
      induction n with
      | zero => simpa [head] using hq.1
      | succ n ih =>
        have hhs : head (n+1) = head n ∪ A n := biUnion_lt_succ A n
        have hs : A n ⊆ tail n := fun x hx => mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,hx⟩⟩
        have e : (⟨head (n+1),hHead (n+1)⟩ : TestedEvent Ω) =
          ⟨head n ∪ A n,(hHead n).union (hA n)⟩ := Subtype.ext hhs
        rw [e,hq.2 ⟨head n,hHead n⟩ ⟨A n,hA n⟩ ((hd n).mono_right hs),ih,Finset.sum_range_succ]
    have hEmpty : (⋂ n, tail n) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
      obtain ⟨_,hix⟩ := mem_iUnion.mp hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hx (i+1))
      obtain ⟨hjl,hjx⟩ := mem_iUnion.mp hj
      exact (Set.disjoint_left.mp (hDis (ne_of_lt (Nat.lt_of_succ_le hjl)))) hix hjx
    have htAnti : Antitone tail := by
      intro n m hnm x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨hil,hix⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hnm.trans hil,hix⟩⟩
    have htP : Tendsto (fun n => P (tail n)) atTop (𝓝 0) := by
      rw [← measure_empty (μ:=P),← hEmpty]
      exact tendsto_measure_iInter_atTop (fun n => (hTail n).nullMeasurableSet) htAnti
        ⟨0,measure_ne_top P _⟩
    have htq : Tendsto (fun n => q ⟨tail n,hTail n⟩) atTop (𝓝 0) := by
      apply ENNReal.tendsto_nhds_zero.2
      intro e he
      filter_upwards [ENNReal.tendsto_nhds_zero.1 htP e he] with n hn
      exact (hBound ⟨tail n,hTail n⟩).trans hn
    have hh : (fun n => (∑ i ∈ Finset.range n,q ⟨A i,hA i⟩) + q ⟨tail n,hTail n⟩) =
        (fun _ : ℕ => q ⟨⋃ i,A i,MeasurableSet.iUnion hA⟩) := by
      funext n
      rw [← hSeq n,← hq.2 _ _ (hd n)]
      congr 1
      exact Subtype.ext (hHA n)
    have hp : Tendsto (fun n => ∑ i ∈ Finset.range n,q ⟨A i,hA i⟩) atTop
        (𝓝 (∑' i,q ⟨A i,hA i⟩)) :=
      (ENNReal.hasSum_iff_tendsto_nat _).1 ENNReal.summable.hasSum
    have hL := hp.add htq
    rw [hh,add_zero] at hL
    exact tendsto_nhds_unique tendsto_const_nhds hL
  let μ := Measure.ofMeasurable (fun A hA => q ⟨A,hA⟩) hq.1 hAdd
  have hμ (A : TestedEvent Ω) : μ A.val=q A := Measure.ofMeasurable_apply _ _
  exact ⟨μ,Measure.le_iff.2 (fun A hA => (hμ ⟨A,hA⟩).le.trans (hBound ⟨A,hA⟩)),hμ⟩

/-- Physical dominated slices, represented in the topology of all
Borel event evaluations. No topology on the outcomes is required. -/
def DomBox (P : Measure Ω) : Set (TestedEvent Ω→ℝ≥0∞) :=
  {q | Subcharge q ∧ ∀ A : TestedEvent Ω, q A≤P A.val}

theorem domBox_closed (P : Measure Ω) : IsClosed (DomBox P) := by
  let Z := {q : TestedEvent Ω→ℝ≥0∞ | q ⟨∅,MeasurableSet.empty⟩=0}
  let C (A B : TestedEvent Ω) :=
    {q : TestedEvent Ω→ℝ≥0∞ | q ⟨A.val∪B.val,A.property.union B.property⟩=q A+q B}
  let U (A : TestedEvent Ω) := {q : TestedEvent Ω→ℝ≥0∞ | q A≤P A.val}
  have e : DomBox P=Z ∩ (⋂ (A : TestedEvent Ω) (B : TestedEvent Ω) (_ : Disjoint A.val B.val), C A B) ∩ (⋂ A : TestedEvent Ω,U A) := by
    ext q
    constructor
    · intro h
      exact ⟨⟨h.1.1,mem_iInter.2 (fun A => mem_iInter.2 (fun B => mem_iInter.2 (h.1.2 A B)))⟩,
        mem_iInter.2 h.2⟩
    · intro h
      exact ⟨⟨h.1.1,fun A B hd => mem_iInter.1 (mem_iInter.1 (mem_iInter.1 h.1.2 A) B) hd⟩,
        mem_iInter.1 h.2⟩
  have hZ : IsClosed Z := by
    change IsClosed {q : TestedEvent Ω→ℝ≥0∞ | q ⟨∅,MeasurableSet.empty⟩=0}
    exact isClosed_eq (continuous_apply _) continuous_const
  have hC (A B : TestedEvent Ω) : IsClosed (C A B) := by
    change IsClosed {q : TestedEvent Ω→ℝ≥0∞ |
      q ⟨A.val∪B.val,A.property.union B.property⟩=q A+q B}
    exact isClosed_eq (continuous_apply _) ((continuous_apply A).add (continuous_apply B))
  have hU (A : TestedEvent Ω) : IsClosed (U A) := by
    change IsClosed {q : TestedEvent Ω→ℝ≥0∞ | q A≤P A.val}
    exact isClosed_le (continuous_apply A) continuous_const
  rw [e]
  exact (hZ.inter (isClosed_iInter (fun A => isClosed_iInter (fun B => isClosed_iInter (fun _ => hC A B))))).inter
    (isClosed_iInter hU)

theorem domBox_compact (P : Measure Ω) : IsCompact (DomBox P) := (domBox_closed P).isCompact

def domBoxOfMeasure (P μ : Measure Ω) (h : μ≤P) : DomBox P :=
  ⟨fun A => μ A.val,⟨⟨measure_empty,fun _A B hAB => measure_union hAB B.property⟩,
    fun A => Measure.le_iff'.1 h A.val⟩⟩

noncomputable def domBoxLaw (P : Measure Ω) [IsFiniteMeasure P] (q : DomBox P) :
    Measure Ω := Classical.choose (dominatedSubcharge_reifies P q.val q.property.1 q.property.2)

theorem domBoxLaw_le (P : Measure Ω) [IsFiniteMeasure P] (q : DomBox P) :
    domBoxLaw P q≤P := (Classical.choose_spec (dominatedSubcharge_reifies P q.val q.property.1 q.property.2)).1

theorem domBoxLaw_apply (P : Measure Ω) [IsFiniteMeasure P] (q : DomBox P) (A : TestedEvent Ω) :
    domBoxLaw P q A.val=q.val A :=
  (Classical.choose_spec (dominatedSubcharge_reifies P q.val q.property.1 q.property.2)).2 A

theorem domBoxLaw_ofMeasure (P : Measure Ω) [IsFiniteMeasure P] (μ : Measure Ω) (h : μ≤P) :
    domBoxLaw P (domBoxOfMeasure P μ h)=μ := by
  ext A hA
  exact domBoxLaw_apply P _ ⟨A,hA⟩

theorem domBox_eval_continuous (P : Measure Ω) [IsFiniteMeasure P] (A : TestedEvent Ω) :
    Continuous (fun q : DomBox P => domBoxLaw P q A.val) := by
  have he : (fun q : DomBox P => domBoxLaw P q A.val)=fun q => q.val A :=
    funext fun q => domBoxLaw_apply P q A
  rw [he]
  exact (continuous_apply A).comp continuous_subtype_val

/-- Every bounded nonnegative *Borel* test, not merely continuous
tests, is continuous on a physical dominated box. Missing mass is
tracked explicitly and need not be constant. -/
theorem domBox_lintegral_continuous (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω→ℝ≥0∞) (hf : Measurable f) (M : ℝ≥0∞) (hM : M≠∞) (hB : ∀ x,f x≤M) :
    Continuous (fun q : DomBox P => ∫⁻ x,f x ∂domBoxLaw P q) := by
  classical
  have hlo (g : Ω→ℝ≥0∞) (hG : ∀ x,g x≤M) :
      LowerSemicontinuous (fun q : DomBox P => ∫⁻ x,g x ∂domBoxLaw P q) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    have he : {q : DomBox P | (∫⁻ x,g x ∂domBoxLaw P q)≤r} =
      ⋂ (s : SimpleFunc Ω ℝ≥0∞), ⋂ (_ : ⇑s≤g), {q : DomBox P | s.lintegral (domBoxLaw P q)≤r} := by
      ext q
      simp only [mem_ofPred_eq,mem_iInter,MeasureTheory.lintegral,iSup_le_iff]
    change IsClosed {q : DomBox P | (∫⁻ x,g x ∂domBoxLaw P q)≤r}
    rw [he]
    refine isClosed_iInter (fun s => isClosed_iInter (fun hs =>
      isClosed_le ?_ continuous_const))
    unfold SimpleFunc.lintegral
    refine continuous_finsetSum _ (fun v hv => ?_)
    obtain ⟨x,rfl⟩ := SimpleFunc.mem_range.1 hv
    exact (ENNReal.continuous_const_mul (ne_top_of_le_ne_top hM ((hs x).trans (hG x)))).comp
      (domBox_eval_continuous P ⟨s ⁻¹' {s x},s.measurable (measurableSet_singleton _)⟩)
  let g := fun x => M-f x
  have mg : Measurable g := measurable_const.sub hf
  have hg (x : Ω) : g x≤M := tsub_le_self
  let H (q : DomBox P) := M*domBoxLaw P q univ
  have hH : Continuous H := (ENNReal.continuous_const_mul hM).comp (domBox_eval_continuous P ⟨univ,MeasurableSet.univ⟩)
  let J (q : DomBox P) := ∫⁻ x,g x ∂domBoxLaw P q
  have hFin (q : DomBox P) : J q≠∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hM (measure_ne_top P univ))
    calc
      J q ≤ ∫⁻ _x,M ∂domBoxLaw P q := lintegral_mono hg
      _ = M*domBoxLaw P q univ := by rw [lintegral_const]
      _ ≤ M*P univ := mul_le_mul_right (Measure.le_iff'.1 (domBoxLaw_le P q) _) _
  apply continuous_iff_lower_upperSemicontinuous.mpr
  refine ⟨hlo f hB,?_⟩
  have hsum (q : DomBox P) : (∫⁻ x,f x ∂domBoxLaw P q)+J q=H q := by
    change (∫⁻ x,f x ∂domBoxLaw P q)+(∫⁻ x,g x ∂domBoxLaw P q)=M*domBoxLaw P q univ
    rw [← lintegral_add_right f mg]
    simp only [g,add_tsub_cancel_of_le (hB _)]
    exact lintegral_const _
  let T := {s : SimpleFunc Ω ℝ≥0∞ // ⇑s≤g}
  have : Nonempty T := ⟨⟨0,fun _ => bot_le⟩⟩
  have hGo (q : DomBox P) : J q=⨆ s : T,s.val.lintegral (domBoxLaw P q) := by
    change (∫⁻ x,g x ∂domBoxLaw P q)=_
    rw [MeasureTheory.lintegral,iSup_subtype']
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro r
  have e : {q : DomBox P | r≤∫⁻ x,f x ∂domBoxLaw P q} =
      ⋂ s : T,{q : DomBox P | r+s.val.lintegral (domBoxLaw P q)≤H q} := by
    ext q
    rw [mem_iInter]
    change (r≤∫⁻ x,f x ∂domBoxLaw P q) ↔ ∀ s : T,r+s.val.lintegral (domBoxLaw P q)≤H q
    rw [show (∫⁻ x,f x ∂domBoxLaw P q)=H q-J q by rw [← hsum,ENNReal.add_sub_cancel_right (hFin q)],
      ENNReal.le_sub_iff_add_le_right (hFin q)
        ((show J q≤(∫⁻ x,f x ∂domBoxLaw P q)+J q from le_add_self).trans_eq (hsum q))]
    rw [hGo,ENNReal.add_iSup,iSup_le_iff]
  change IsClosed {q : DomBox P | r≤∫⁻ x,f x ∂domBoxLaw P q}
  rw [e]
  refine isClosed_iInter (fun s => isClosed_le (continuous_const.add ?_) hH)
  unfold SimpleFunc.lintegral
  refine continuous_finsetSum _ (fun v hv => ?_)
  obtain ⟨x,rfl⟩ := SimpleFunc.mem_range.1 hv
  exact (ENNReal.continuous_const_mul (ne_top_of_le_ne_top hM ((s.property x).trans (hg x)))).comp
    (domBox_eval_continuous P ⟨s.val ⁻¹' {s.val x},s.val.measurable (measurableSet_singleton _)⟩)

#print axioms dominatedSubcharge_reifies
#print axioms domBox_compact
#print axioms domBox_lintegral_continuous

end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead
open InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section ObservationLift
variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  [StandardBorelSpace Ω] [Nonempty Ω]

noncomputable def observedLift (μ : Measure Ω) (p : Ω→A) (q : Measure A) : Measure Ω :=
  (q ⊗ₘ stdCondKernel (observationLaw μ p)).snd

theorem observedLift_apply (μ : Measure Ω) (p : Ω→A) (q : Measure A) [SFinite q]
    (E : TestedEvent Ω) :
    observedLift μ p q E.val=∫⁻ a,conditionalStandard (observationLaw μ p) a E.val ∂q := by
  let κ := stdCondKernel (observationLaw μ p)
  change ((q ⊗ₘ κ).map Prod.snd) E.val=_
  rw [Measure.map_apply measurable_snd E.property,
    show Prod.snd ⁻¹' E.val=univ×ˢ E.val from (univ_prod (t := E.val)).symm,
    Measure.compProd_apply_prod MeasurableSet.univ E.property,setLIntegral_univ]
  rfl

theorem observedLift_mass (μ : Measure Ω) (p : Ω→A) (q : Measure A) [SFinite q] :
    observedLift μ p q univ=q univ := by
  rw [show observedLift μ p q univ=∫⁻ a,conditionalStandard (observationLaw μ p) a univ ∂q
    from observedLift_apply μ p q ⟨univ,MeasurableSet.univ⟩]
  simp

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem observationLaw_snd (μ : Measure Ω) {p : Ω→A} (mp : Measurable p) :
    (observationLaw μ p).snd=μ := by
  change (μ.map (fun x => (p x,x))).map Prod.snd=μ
  have h : Measurable (fun x => (p x,x)) := mp.prodMk measurable_id
  rw [Measure.map_map measurable_snd h]
  exact Measure.map_id

theorem observedLift_base (μ : Measure Ω) [IsFiniteMeasure μ] {p : Ω→A} (mp : Measurable p) :
    observedLift μ p (μ.map p)=μ := by
  unfold observedLift
  rw [← observationLaw_fst μ mp,← conditionalStandard_compProd]
  exact observationLaw_snd μ mp

/-- Exact observation-adapted density implementation of a prefix
submeasure; uses the real conditional of the fixed physical tape. -/
theorem observedLift_withDensity (μ : Measure Ω) [IsFiniteMeasure μ]
    {p : Ω→A} (mp : Measurable p) (f : A→ℝ≥0∞) (mf : Measurable f)
    [IsFiniteMeasure ((μ.map p).withDensity f)] :
    observedLift μ p ((μ.map p).withDensity f)=μ.withDensity (f ∘ p) := by
  let K := stdCondKernel (observationLaw μ p)
  ext E mE
  let g := fun x : Ω => E.indicator (fun _ => (1 : ℝ≥0∞)) x
  have mg : Measurable g := measurable_const.indicator mE
  have mk : Measurable (fun a => (K a) E) :=
    (Measure.measurable_coe mE).comp K.measurable
  let F (z : A×Ω) := f z.1*g z.2
  have mF : Measurable F := (mf.comp measurable_fst).mul (mg.comp measurable_snd)
  have mfP : Measurable (f ∘ p) := mf.comp mp
  rw [show observedLift μ p ((μ.map p).withDensity f) E =
    ∫⁻ a,(K a) E ∂(μ.map p).withDensity f from observedLift_apply μ p _ ⟨E,mE⟩,
    lintegral_withDensity_eq_lintegral_mul _ mf mk,withDensity_apply _ mE,
    ← lintegral_indicator mE]
  have h₁ : (∫⁻ a,f a*(K a) E ∂μ.map p)=
      ∫⁻ z,F z ∂observationLaw μ p := by
    rw [conditionalStandard_compProd (observationLaw μ p),observationLaw_fst μ mp,Measure.lintegral_compProd mF]
    apply lintegral_congr
    intro a
    change f a*(K a) E = ∫⁻ b,f a*g b ∂K a
    rw [lintegral_const_mul _ mg]
    have h : (∫⁻ b,g b ∂K a)=(K a) E := lintegral_indicator_one mE
    rw [h]
  change (∫⁻ a,f a*(K a) E ∂μ.map p)=∫⁻ x,E.indicator (f ∘ p) x ∂μ
  have hObs : Measurable (fun x => (p x,x)) := mp.prodMk measurable_id
  rw [h₁,observationLaw,lintegral_map mF hObs]
  apply lintegral_congr
  intro x
  change f (p x)*g x=E.indicator (f ∘ p) x
  by_cases hx : x∈E <;> simp [g,hx,Function.comp_apply]

/-- The actual RN density of a dominated observation slice is between
zero and one almost everywhere; no assumption of a global version
bounded pointwise appears in this lemma. -/
theorem observedSlice_density_ae_one (P q : Measure A) [IsFiniteMeasure P] [IsFiniteMeasure q]
    (hq : q≤P) : ∀ᵐ a ∂P, q.rnDeriv P a≤1 := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
  intro E _ _
  rw [setLIntegral_const,one_mul]
  exact (Measure.setLIntegral_rnDeriv_le E).trans (Measure.le_iff'.1 hq E)

theorem observedLift_rnDeriv (μ : Measure Ω) [IsFiniteMeasure μ] {p : Ω→A} (mp : Measurable p)
    (q : Measure A) (hq : q≤μ.map p) :
    observedLift μ p q=μ.withDensity (q.rnDeriv (μ.map p) ∘ p) := by
  let _ : IsFiniteMeasure q := isFiniteMeasure_of_le _ hq
  have he := Measure.withDensity_rnDeriv_eq _ _ hq.absolutelyContinuous
  let _ : IsFiniteMeasure ((μ.map p).withDensity (q.rnDeriv (μ.map p))) := he.symm ▸
    (inferInstance : IsFiniteMeasure q)
  have h := observedLift_withDensity μ mp (q.rnDeriv (μ.map p)) (Measure.measurable_rnDeriv _ _)
  rwa [he] at h

theorem observedLift_mono (μ : Measure Ω) (p : Ω→A) (q r : Measure A) [SFinite q] [SFinite r]
    (h : q≤r) : observedLift μ p q≤observedLift μ p r := by
  apply Measure.le_iff.2
  intro E mE
  exact (observedLift_apply μ p q ⟨E,mE⟩).le.trans
    ((lintegral_mono' h le_rfl).trans_eq (observedLift_apply μ p r ⟨E,mE⟩).symm)

theorem observedLift_event_continuous (μ : Measure Ω) [IsFiniteMeasure μ] (p : Ω→A)
    (E : TestedEvent Ω) :
    Continuous (fun q : DomBox (μ.map p) => observedLift μ p (domBoxLaw (μ.map p) q) E.val) := by
  let g (a : A) := conditionalStandard (observationLaw μ p) a E.val
  have mg : Measurable g := (Measure.measurable_coe E.property).comp (measurable_conditionalStandard _)
  have hg (a : A) : g a≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have e : (fun q : DomBox (μ.map p) => observedLift μ p (domBoxLaw (μ.map p) q) E.val) =
      fun q => ∫⁻ a,g a ∂domBoxLaw (μ.map p) q := by
    funext q
    have : IsFiniteMeasure (domBoxLaw (μ.map p) q) := isFiniteMeasure_of_le _ (domBoxLaw_le _ q)
    exact observedLift_apply _ _ _ E
  rw [e]
  exact domBox_lintegral_continuous (μ.map p) g mg 1 ENNReal.one_ne_top hg

#print axioms observedLift_withDensity
#print axioms observedLift_rnDeriv
#print axioms observedLift_event_continuous

end ObservationLift
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function
open scoped MeasureTheory ENNReal Topology BigOperators Classical

section OccupationSpace
variable {Ω J : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {A : J→Type*} [∀ j, MeasurableSpace (A j)]

abbrev OccupationSpace (μ : Measure Ω) (p : ∀ j, Ω→A j) :=
  ∀ j, DomBox (μ.map (p j))

instance occupancy_compactSpace (μ : Measure Ω) (p : ∀ j, Ω→A j) :
    CompactSpace (OccupationSpace μ p) := by
  let _ : ∀ j, CompactSpace (DomBox (μ.map (p j))) :=
    fun j => isCompact_iff_compactSpace.mp (domBox_compact (μ.map (p j)))
  infer_instance

noncomputable def occupationSlice (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (q : OccupationSpace μ p) (j : J) : Measure Ω :=
  observedLift μ (p j) (domBoxLaw (μ.map (p j)) (q j))

theorem occupationSlice_eval_continuous (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (j : J) (E : TestedEvent Ω) :
    Continuous (fun q : OccupationSpace μ p => occupationSlice μ p q j E.val) :=
  (observedLift_event_continuous μ (p j) E).comp (continuous_apply j)

/-- Physical capacity budgets: closed finite-prefix inequalities
really compare submeasures on the tape, not just their total masses. -/
def AdmissibleOccupation (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j) :
    Set (OccupationSpace μ p) :=
  {q | ∀ F : Finset J, (∑ j∈F, occupationSlice μ p q j)≤μ}

theorem admissibleOccupation_closed (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j) :
    IsClosed (AdmissibleOccupation μ p) := by
  have eq : AdmissibleOccupation μ p=⋂ (F : Finset J) (E : TestedEvent Ω),
      {q | ∑ j∈F, occupationSlice μ p q j E.val≤μ E.val} := by
    ext q
    constructor
    · intro h
      exact mem_iInter.2 (fun F => mem_iInter.2 (fun E => by
        have he := Measure.le_iff'.1 (h F) E.val
        rwa [Measure.finsetSum_apply] at he))
    · intro h F
      exact Measure.le_iff.2 (fun s hs => by
        rw [Measure.finsetSum_apply]
        exact mem_iInter.1 (mem_iInter.1 h F) ⟨s,hs⟩)
  rw [eq]
  apply isClosed_iInter
  intro F
  apply isClosed_iInter
  intro E
  exact isClosed_le (continuous_finsetSum _ (fun j _ => occupationSlice_eval_continuous μ p j E)) continuous_const

theorem admissibleOccupation_compact (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j) :
    IsCompact (AdmissibleOccupation μ p) := (admissibleOccupation_closed μ p).isCompact

noncomputable def occupationDeadline (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (F : Finset J) (q : OccupationSpace μ p) : ℝ≥0∞ :=
  ∑ j∈F,occupationSlice μ p q j univ

theorem occupationDeadline_continuous (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (F : Finset J) : Continuous (occupationDeadline μ p F) :=
  continuous_finsetSum _ (fun j _ => occupationSlice_eval_continuous μ p j ⟨univ,MeasurableSet.univ⟩)

theorem occupationDeadline_le (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (F : Finset J) (q : AdmissibleOccupation μ p) : occupationDeadline μ p F q.val≤μ univ := by
  have h := Measure.le_iff'.1 (q.property F) univ
  rwa [Measure.finsetSum_apply] at h

noncomputable def occupationOutput (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (a : J→Ω→Ω) (q : OccupationSpace μ p) : Measure Ω :=
  Measure.sum (fun j => (occupationSlice μ p q j).map (a j))

theorem occupationOutput_eval_lsc (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (a : J→Ω→Ω) (ma : ∀ j, Measurable (a j)) (E : TestedEvent Ω) :
    LowerSemicontinuous (fun q : OccupationSpace μ p => occupationOutput μ p a q E.val) := by
  have eq : (fun q : OccupationSpace μ p => occupationOutput μ p a q E.val)=
      fun q => ⨆ F : Finset J, ∑ j∈F,occupationSlice μ p q j (a j ⁻¹' E.val) := by
    funext q
    rw [occupationOutput,Measure.sum_apply _ E.property]
    simp_rw [Measure.map_apply (ma _) E.property]
    exact ENNReal.tsum_eq_iSup_sum
  rw [eq]
  exact lowerSemicontinuous_iSup (fun F =>
    (continuous_finsetSum _ (fun j _ => occupationSlice_eval_continuous μ p j ⟨_,ma j E.property⟩)).lowerSemicontinuous)

theorem occupationOutput_mass_le (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (a : J→Ω→Ω) (ma : ∀ j, Measurable (a j)) (q : AdmissibleOccupation μ p) :
    occupationOutput μ p a q.val univ≤μ univ := by
  rw [occupationOutput,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.map_apply (ma _) MeasurableSet.univ,preimage_univ]
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le (fun F => occupationDeadline_le μ p F q)

theorem occupationDeadline_le_output_mass (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (a : J→Ω→Ω) (ma : ∀ j, Measurable (a j)) (F : Finset J) (q : OccupationSpace μ p) :
    occupationDeadline μ p F q≤occupationOutput μ p a q univ := by
  rw [occupationOutput,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.map_apply (ma _) MeasurableSet.univ,preimage_univ]
  rw [ENNReal.tsum_eq_iSup_sum]
  exact le_iSup (fun F => ∑ j∈F,occupationSlice μ p q j univ) F

/-- Realize the infinite list of deadline and output upper tests
simultaneously on the same physical terminal occupation. -/
theorem occupation_closed_quota_compactness
    {K L : Type*} (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (a : J→Ω→Ω) (ma : ∀ j, Measurable (a j))
    (F : K→Finset J) (b : K→ℝ≥0∞) (E : L→TestedEvent Ω) (c : L→ℝ≥0∞)
    (hFin : ∀ S : Finset K, ∀ T : Finset L, ∃ q∈AdmissibleOccupation μ p,
      (∀ k∈S,b k≤occupationDeadline μ p (F k) q) ∧
      ∀ l∈T,occupationOutput μ p a q (E l).val≤c l) :
    ∃ q∈AdmissibleOccupation μ p, (∀ k,b k≤occupationDeadline μ p (F k) q) ∧
      (∀ l,occupationOutput μ p a q (E l).val≤c l) := by
  classical
  let Q (i : K⊕L) : Set (AdmissibleOccupation μ p) :=
    match i with
    | .inl k => {q | b k≤occupationDeadline μ p (F k) q.val}
    | .inr l => {q | occupationOutput μ p a q.val (E l).val≤c l}
  have hC (i) : IsClosed (Q i) := by
    cases i with
    | inl k =>
      exact isClosed_le continuous_const ((occupationDeadline_continuous μ p (F k)).comp continuous_subtype_val)
    | inr l =>
      have hc := (lowerSemicontinuous_iff_isClosed_preimage.1
        (occupationOutput_eval_lsc μ p a ma (E l))) (c l)
      exact hc.preimage continuous_subtype_val
  have hAll (U : Finset (K⊕L)) : (⋂ i∈U,Q i).Nonempty := by
    obtain ⟨q,hq,hK,hL⟩ := hFin (U.preimage Sum.inl (by exact Sum.inl_injective.injOn))
      (U.preimage Sum.inr (by exact Sum.inr_injective.injOn))
    refine ⟨⟨q,hq⟩,mem_iInter.2 (fun i => mem_iInter.2 (fun hi => ?_))⟩
    cases i with
    | inl k => exact hK k (by simpa only [Finset.mem_preimage] using hi)
    | inr l => exact hL l (by simpa only [Finset.mem_preimage] using hi)
  have : CompactSpace (AdmissibleOccupation μ p) := isCompact_iff_compactSpace.mp (admissibleOccupation_compact μ p)
  obtain ⟨q,hq⟩ := CompactSpace.iInter_nonempty hC hAll
  exact ⟨q.val,q.property,fun k => mem_iInter.1 hq (.inl k),fun l => mem_iInter.1 hq (.inr l)⟩

#print axioms admissibleOccupation_compact
#print axioms occupationOutput_eval_lsc
#print axioms occupation_closed_quota_compactness

end OccupationSpace
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead
open scoped MeasureTheory ENNReal Topology BigOperators Classical

section SeedIntervals
variable {Ω : Type*} [MeasurableSpace Ω]

/-- For the exact printed independent uniform seed, a half-open
terminal interval has its literal length even at 0 or 1. -/
theorem uniformReal_Ico_exact {l u : ℝ} (hl : 0≤l) (hu : u≤1) :
    uniformReal (Ico l u)=ENNReal.ofReal (u-l) := by
  rw [uniformReal,Measure.restrict_apply measurableSet_Ico]
  have hAE : ∀ᵐ x : ℝ ∂volume, x≠0 := ae_iff.2 (by
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ)))
  have h : Ico l u∩Ioo (0 : ℝ) 1 =ᵐ[volume] Ico l u := by
    filter_upwards [hAE] with x hx
    apply propext
    change (x∈Ico l u ∧ x∈Ioo 0 1) ↔ x∈Ico l u
    refine ⟨And.left,fun hx' => ⟨hx',?_⟩⟩
    exact ⟨lt_of_le_of_ne (hl.trans hx'.1) (Ne.symm hx),hx'.2.trans_le hu⟩
  rw [measure_congr h,Real.volume_Ico]

def terminalSeedEvent (lo hi : Ω→ℝ) : Set (Ω×ℝ) :=
  {z | lo z.1≤z.2 ∧ z.2<hi z.1}

theorem terminalSeedEvent_measurable (lo hi : Ω→ℝ) (ml : Measurable lo) (mh : Measurable hi) :
    MeasurableSet (terminalSeedEvent lo hi) :=
  (measurableSet_le (ml.comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd (mh.comp measurable_fst))

/-- Seed selection on real intervals has exactly the prescribed
physical density as input marginal. No replacement law is introduced. -/
theorem terminalSeedEvent_source_law (μ : Measure Ω) [SFinite μ]
    (lo hi : Ω→ℝ) (ml : Measurable lo) (mh : Measurable hi)
    (hl : ∀ x,0≤lo x) (hh : ∀ x,hi x≤1) :
    ((μ.prod uniformReal).restrict (terminalSeedEvent lo hi)).map Prod.fst=
      μ.withDensity (fun x => ENNReal.ofReal (hi x-lo x)) := by
  let B := terminalSeedEvent lo hi
  have mB : MeasurableSet B := terminalSeedEvent_measurable lo hi ml mh
  ext E mE
  rw [Measure.map_apply measurable_fst mE,Measure.restrict_apply (measurable_fst mE),
    withDensity_apply _ mE,Measure.prod_apply ((measurable_fst mE).inter mB),
    ← lintegral_indicator mE]
  apply lintegral_congr
  intro x
  by_cases hx : x∈E
  · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' E∩B)=Ico (lo x) (hi x) := by
      ext u
      change (x∈E ∧ lo x≤u ∧ u<hi x) ↔ lo x≤u ∧ u<hi x
      simp only [hx,true_and]
    rw [he,uniformReal_Ico_exact (hl x) (hh x),indicator_of_mem hx]
  · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' E∩B)=∅ := by
      ext u
      change (x∈E ∧ lo x≤u ∧ u<hi x) ↔ False
      simp only [hx,false_and]
    rw [he,measure_empty,indicator_of_notMem hx]

noncomputable def cappedPrefixLength (a : ℕ→Ω→ℝ≥0∞) (n : ℕ) (x : Ω) : ℝ :=
  (min 1 (∑ i∈Finset.range n,a i x)).toReal

theorem cappedPrefixLength_measurable (a : ℕ→Ω→ℝ≥0∞) (ma : ∀ n, Measurable (a n)) (n : ℕ) :
    Measurable (cappedPrefixLength a n) :=
  (measurable_const.min (Finset.measurable_sum _ (fun i _ => ma i))).ennreal_toReal

omit [MeasurableSpace Ω] in
theorem cappedPrefixLength_le_one (a : ℕ→Ω→ℝ≥0∞) (n : ℕ) (x : Ω) :
    cappedPrefixLength a n x≤1 := by
  simpa only [cappedPrefixLength,ENNReal.toReal_one] using
    (ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left (1:ℝ≥0∞) (∑ i∈Finset.range n,a i x)))

omit [MeasurableSpace Ω] in
theorem cappedPrefixLength_monotone (a : ℕ→Ω→ℝ≥0∞) (x : Ω) :
    Monotone (fun n => cappedPrefixLength a n x) := by
  intro n m h
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    (min_le_min le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h)
      (fun _ _ _ => bot_le)))

noncomputable def seedStopSlot (a : ℕ→Ω→ℝ≥0∞) (n : ℕ) : Set (Ω×ℝ) :=
  terminalSeedEvent (cappedPrefixLength a n) (cappedPrefixLength a (n+1))

theorem seedStopSlot_measurable (a : ℕ→Ω→ℝ≥0∞) (ma : ∀ n, Measurable (a n)) (n : ℕ) :
    MeasurableSet (seedStopSlot a n) :=
  terminalSeedEvent_measurable _ _ (cappedPrefixLength_measurable a ma n)
    (cappedPrefixLength_measurable a ma (n+1))

omit [MeasurableSpace Ω] in
theorem seedStopSlot_disjoint (a : ℕ→Ω→ℝ≥0∞) :
    Pairwise (Disjoint on seedStopSlot a) := by
  intro n m h
  refine Set.disjoint_left.2 fun z hz hy => ?_
  rcases lt_or_gt_of_ne h with e | e
  · exact (not_lt_of_ge (hy.1.trans' ((cappedPrefixLength_monotone a z.1) e))) hz.2
  · exact (not_lt_of_ge (hz.1.trans' ((cappedPrefixLength_monotone a z.1) e))) hy.2

/-- The clipped, prospective seed implementation is globally Borel
and exactly preserves every physical slot, including null inputs
where a chosen density version violates a budget. -/
theorem seedStopSlot_source_law (μ : Measure Ω) [SFinite μ] (a : ℕ→Ω→ℝ≥0∞)
    (ma : ∀ n, Measurable (a n))
    (h : ∀ n, ∀ᵐ x ∂μ, ∑ i∈Finset.range n,a i x≤1) (n : ℕ) :
    ((μ.prod uniformReal).restrict (seedStopSlot a n)).map Prod.fst=μ.withDensity (a n) := by
  rw [seedStopSlot,terminalSeedEvent_source_law μ _ _ (cappedPrefixLength_measurable a ma n)
    (cappedPrefixLength_measurable a ma (n+1)) (fun _ => ENNReal.toReal_nonneg)
    (cappedPrefixLength_le_one a (n+1))]
  apply withDensity_congr_ae
  filter_upwards [h n,h (n+1)] with x hx hy
  have hs : (∑ i∈Finset.range n,a i x)≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hx
  have ha : a n x≠∞ := by
    rw [Finset.sum_range_succ] at hy
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hy)
  change ENNReal.ofReal ((min 1 (∑ i∈Finset.range (n+1),a i x)).toReal -
    (min 1 (∑ i∈Finset.range n,a i x)).toReal)=a n x
  rw [min_eq_right hy,min_eq_right hx,Finset.sum_range_succ,
    ENNReal.toReal_add hs ha,add_sub_cancel_left,ENNReal.ofReal_toReal ha]

omit [MeasurableSpace Ω] in
theorem seedStopSlot_observable {A : Type*} [MeasurableSpace A] (p : Ω→A)
    (a : ℕ→Ω→ℝ≥0∞) (n : ℕ)
    (h : ∀ i≤n,∃ a' : A→ℝ≥0∞, Measurable a' ∧ a i=a' ∘ p) :
    ∃ E : Set (A×ℝ), MeasurableSet E ∧
      seedStopSlot a n=(fun z : Ω×ℝ => (p z.1,z.2)) ⁻¹' E := by
  classical
  choose f mf he using fun i : Fin (n+1) => h i.val (Nat.le_of_lt_succ i.isLt)
  let b (i : ℕ) : A→ℝ≥0∞ := if hi : i<n+1 then f ⟨i,hi⟩ else 0
  have mb (i : ℕ) : Measurable (b i) := by
    by_cases hi : i<n+1
    · simpa only [b,dite_eq_left hi] using mf ⟨i,hi⟩
    · simpa only [b,dite_eq_right hi] using (measurable_zero : Measurable (0 : A→ℝ≥0∞))
  have be (i : ℕ) (hi : i<n+1) (x : Ω) : b i (p x)=a i x := by
    simp only [b,dite_eq_left hi]
    exact (congrFun (he ⟨i,hi⟩) x).symm
  have e (k : ℕ) (hk : k≤n+1) (x : Ω) :
    cappedPrefixLength b k (p x)=cappedPrefixLength a k x := by
    unfold cappedPrefixLength
    congr 2
    exact Finset.sum_congr rfl (fun i hi => be i ((Finset.mem_range.1 hi).trans_le hk) x)
  refine ⟨seedStopSlot b n,seedStopSlot_measurable b mb n,?_⟩
  ext z
  change (cappedPrefixLength a n z.1≤z.2 ∧ z.2<cappedPrefixLength a (n+1) z.1) ↔
    cappedPrefixLength b n (p z.1)≤z.2 ∧ z.2<cappedPrefixLength b (n+1) (p z.1)
  rw [e n (Nat.le_succ n),e (n+1) le_rfl]

#print axioms seedStopSlot_source_law
#print axioms seedStopSlot_observable

end SeedIntervals
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function
open scoped MeasureTheory ENNReal Topology BigOperators Classical

/-- Tape indexing is zero-based internally; a stage indexed by n
has read exactly the first n+1 coordinates. -/
abbrev PhysicalTape (S : Type*) := ℕ→S
abbrev TapePrefix (S : Type*) (n : ℕ) := Fin (n+1)→S
abbrev PrefixPermutation (n : ℕ) := Equiv.Perm (Fin (n+1))
abbrev PhysicalTerminalSlot := Σ n : ℕ, PrefixPermutation n

@[expose] def physicalPrefix {S : Type*} (n : ℕ) (x : PhysicalTape S) : TapePrefix S n :=
  fun i => x i.val

theorem physicalPrefix_measurable {S : Type*} [MeasurableSpace S] (n : ℕ) :
    Measurable (physicalPrefix (S := S) n) :=
  measurable_pi_iff.2 (fun i => measurable_pi_apply i.val)

@[expose] def restrictTapePrefix {S : Type*} {n m : ℕ} (h : n≤m) (x : TapePrefix S m) : TapePrefix S n :=
  fun i => x ⟨i.val,i.isLt.trans_le (Nat.succ_le_succ h)⟩

theorem restrictTapePrefix_measurable {S : Type*} [MeasurableSpace S] {n m : ℕ} (h : n≤m) :
    Measurable (restrictTapePrefix (S := S) h) :=
  measurable_pi_iff.2 (fun _ => measurable_pi_apply _)

theorem physicalPrefix_factors {S : Type*} {n m : ℕ} (h : n≤m) :
    physicalPrefix (S := S) n=restrictTapePrefix h ∘ physicalPrefix m := rfl

/-- True permutation of the actual tape, fixing the entirely unread
suffix. No abstract transition is used for the terminal output. -/
def physicalPermuteTape {S : Type*} (j : PhysicalTerminalSlot) (x : PhysicalTape S) : PhysicalTape S :=
  fun i => if hi : i<j.1+1 then x (j.2.symm ⟨i,hi⟩).val else x i

theorem physicalPermuteTape_measurable {S : Type*} [MeasurableSpace S] (j : PhysicalTerminalSlot) :
    Measurable (physicalPermuteTape (S := S) j) := by
  apply measurable_pi_iff.2
  intro i
  by_cases h : i<j.1+1
  · simpa only [physicalPermuteTape,dite_eq_left h] using
      (measurable_pi_apply (j.2.symm ⟨i,h⟩).val : Measurable (fun x : PhysicalTape S => x _))
  · simpa only [physicalPermuteTape,dite_eq_right h] using
      (measurable_pi_apply i : Measurable (fun x : PhysicalTape S => x i))

theorem physicalPermuteTape_outside {S : Type*} (j : PhysicalTerminalSlot) (x : PhysicalTape S)
    {i : ℕ} (hi : j.1 + 1 ≤ i) : physicalPermuteTape j x i=x i := by
  rw [physicalPermuteTape,dite_eq_right (not_lt_of_ge hi)]

noncomputable def terminalOffset (n : ℕ) : ℕ :=
  ∑ i∈Finset.range n,Fintype.card (PrefixPermutation i)

theorem terminalOffset_monotone : Monotone terminalOffset := by
  intro n m h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) (fun _ _ _ => Nat.zero_le _)

noncomputable def physicalTerminalCode (j : PhysicalTerminalSlot) : ℕ :=
  terminalOffset j.1+(Fintype.equivFin (PrefixPermutation j.1) j.2).val

theorem physicalTerminalCode_lt_of_stage_lt {i j : PhysicalTerminalSlot} (h : i.1<j.1) :
    physicalTerminalCode i<physicalTerminalCode j := by
  calc
    physicalTerminalCode i<terminalOffset i.1+Fintype.card (PrefixPermutation i.1) :=
      Nat.add_lt_add_left (Fintype.equivFin (PrefixPermutation i.1) i.2).isLt _
    _=terminalOffset (i.1+1) := by rw [terminalOffset,terminalOffset,Finset.sum_range_succ]
    _≤terminalOffset j.1 := terminalOffset_monotone h
    _≤physicalTerminalCode j := Nat.le_add_right _ _

theorem physicalTerminalCode_injective : Injective physicalTerminalCode := by
  rintro ⟨n,u⟩ ⟨m,v⟩ h
  have hm : n=m := by
    have h₁ : ¬ n<m := fun hn => (physicalTerminalCode_lt_of_stage_lt (i := ⟨n,u⟩)
      (j := ⟨m,v⟩) hn).ne h
    have h₂ : ¬ m<n := fun hn => (physicalTerminalCode_lt_of_stage_lt (i := ⟨m,v⟩)
      (j := ⟨n,u⟩) hn).ne h.symm
    omega
  subst m
  congr 1
  apply (Fintype.equivFin (PrefixPermutation n)).injective
  apply Fin.ext
  change terminalOffset n+(Fintype.equivFin (PrefixPermutation n) u).val =
    terminalOffset n+(Fintype.equivFin (PrefixPermutation n) v).val at h
  exact Nat.add_left_cancel h

instance physicalTerminalSlot_countable : Countable PhysicalTerminalSlot :=
  physicalTerminalCode_injective.countable

def physicalDeadlineSlots (N : ℕ) : Finset PhysicalTerminalSlot :=
  (Finset.range N).sigma (fun _ => Finset.univ)

theorem mem_physicalDeadlineSlots {j : PhysicalTerminalSlot} {N : ℕ} :
    j∈physicalDeadlineSlots N ↔ j.1+1≤N := by
  simp [physicalDeadlineSlots]

theorem physicalDeadlineSlots_monotone : Monotone physicalDeadlineSlots := by
  intro n m h j hj
  exact mem_physicalDeadlineSlots.2 ((mem_physicalDeadlineSlots.1 hj).trans h)

theorem physicalDeadlineSlots_exhaust :
    ∀ F : Finset PhysicalTerminalSlot, ∃ N, F⊆physicalDeadlineSlots N := by
  intro F
  refine ⟨F.sup (fun j => j.1+1),fun j hj => mem_physicalDeadlineSlots.2 ?_⟩
  exact Finset.le_sup (f := fun j : PhysicalTerminalSlot => j.1+1) hj

#print axioms physicalPermuteTape_measurable
#print axioms physicalTerminalCode_injective
#print axioms physicalDeadlineSlots_exhaust

end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section ExactDensities
variable {Ω J : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {A : J→Type*} [∀ j, MeasurableSpace (A j)]

noncomputable def occupationPrefixDensity (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (q : OccupationSpace μ p) (j : J) : A j→ℝ≥0∞ :=
  (domBoxLaw (μ.map (p j)) (q j)).rnDeriv (μ.map (p j))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem occupationPrefixDensity_measurable (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j, Ω→A j)
    (q : OccupationSpace μ p) (j : J) :
    Measurable (occupationPrefixDensity μ p q j) := Measure.measurable_rnDeriv _ _

theorem occupationSlice_eq_density (μ : Measure Ω) [IsFiniteMeasure μ]
    (p : ∀ j, Ω→A j) (mp : ∀ j, Measurable (p j)) (q : OccupationSpace μ p) (j : J) :
    occupationSlice μ p q j=μ.withDensity (occupationPrefixDensity μ p q j ∘ p j) :=
  observedLift_rnDeriv μ (mp j) _ (domBoxLaw_le _ (q j))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem finite_withDensity_sum (μ : Measure Ω) (F : Finset J) (f : J→Ω→ℝ≥0∞)
    (mf : ∀ i∈F, Measurable (f i)) :
    (∑ i∈F, μ.withDensity (f i))=μ.withDensity (fun x => ∑ i∈F,f i x) := by
  ext E mE
  rw [Measure.finsetSum_apply,withDensity_apply _ mE,lintegral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => withDensity_apply _ mE)
  · exact fun i hi => mf i hi

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem measurable_density_ae_le_one_of_cap (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω→ℝ≥0∞) (mf : Measurable f) (cap : μ.withDensity f≤μ) :
    ∀ᵐ x ∂μ,f x≤1 := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite mf
  intro E mE _
  rw [setLIntegral_const,one_mul,← withDensity_apply _ mE]
  exact Measure.le_iff'.1 cap E

theorem occupationPrefixDensity_sum_ae_le_one (μ : Measure Ω) [IsFiniteMeasure μ]
    (p : ∀ j, Ω→A j) (mp : ∀ j, Measurable (p j))
    (q : AdmissibleOccupation μ p) (F : Finset J) :
    ∀ᵐ x ∂μ, (∑ j∈F,occupationPrefixDensity μ p q.val j (p j x))≤1 := by
  let f (j : J) := occupationPrefixDensity μ p q.val j ∘ p j
  have mf (j) : Measurable (f j) :=
    (occupationPrefixDensity_measurable μ p q.val j).comp (mp j)
  apply measurable_density_ae_le_one_of_cap μ _ (Finset.measurable_sum _ (fun j _ => mf j))
  rw [← finite_withDensity_sum μ F f (fun j _ => mf j)]
  exact (Finset.sum_congr rfl (fun j _ => (occupationSlice_eq_density μ p mp q.val j).symm)).le.trans (q.property F)

end ExactDensities

section ActualTapePolicy
variable {S : Type*} [MeasurableSpace S]

/-- A physical rule contains an actual stopping event for each allowed
finite permutation. Its stage event is read from precisely that prefix
and the one independent uniform seed; disjointness is pointwise. -/
structure PhysicalReadRule (S : Type*) [MeasurableSpace S] where
  stop : PhysicalTerminalSlot→Set (PhysicalTape S×ℝ)
  localEvent : ∀ j,∃ E : Set (TapePrefix S j.1×ℝ), MeasurableSet E ∧
    stop j=(fun z : PhysicalTape S×ℝ => (physicalPrefix j.1 z.1,z.2)) ⁻¹' E
  disjoint : Pairwise (Disjoint on stop)

theorem physicalReadRule_stop_measurable (R : PhysicalReadRule S) (j : PhysicalTerminalSlot) :
    MeasurableSet (R.stop j) := by
  obtain ⟨E,mE,hE⟩ := R.localEvent j
  rw [hE]
  exact ((physicalPrefix_measurable j.1).comp measurable_fst |>.prodMk measurable_snd) mE

noncomputable def physicalRuleInputSlice (μ : Measure (PhysicalTape S))
    (R : PhysicalReadRule S) (j : PhysicalTerminalSlot) : Measure (PhysicalTape S) :=
  ((μ.prod uniformReal).restrict (R.stop j)).map Prod.fst

noncomputable def physicalRuleOutput (μ : Measure (PhysicalTape S))
    (R : PhysicalReadRule S) : Measure (PhysicalTape S) :=
  Measure.sum (fun j => (physicalRuleInputSlice μ R j).map (physicalPermuteTape j))

noncomputable def physicalRuleDeadline (μ : Measure (PhysicalTape S))
    (R : PhysicalReadRule S) (N : ℕ) : ℝ≥0∞ :=
  (μ.prod uniformReal) (⋃ j∈physicalDeadlineSlots N,R.stop j)

noncomputable def physicalRuleStopProbability (μ : Measure (PhysicalTape S)) (R : PhysicalReadRule S) : ℝ≥0∞ :=
  (μ.prod uniformReal) (⋃ j,R.stop j)

theorem physicalRuleDeadline_finite_sum (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (R : PhysicalReadRule S) (N : ℕ) :
    physicalRuleDeadline μ R N=∑ j∈physicalDeadlineSlots N,physicalRuleInputSlice μ R j univ := by
  rw [physicalRuleDeadline,measure_biUnion_finset (μ := μ.prod uniformReal)
    (s := physicalDeadlineSlots N) (fun _ _ _ _ h => R.disjoint h)
    (fun j _ => physicalReadRule_stop_measurable R j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [physicalRuleInputSlice,Measure.map_apply measurable_fst MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]

theorem physicalRuleOutput_mass (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ] (R : PhysicalReadRule S) :
    physicalRuleOutput μ R univ=physicalRuleStopProbability μ R := by
  rw [physicalRuleOutput,Measure.sum_apply _ MeasurableSet.univ,physicalRuleStopProbability,
    measure_iUnion R.disjoint (physicalReadRule_stop_measurable R)]
  apply tsum_congr
  intro j
  rw [Measure.map_apply (physicalPermuteTape_measurable j) MeasurableSet.univ,preimage_univ,
    physicalRuleInputSlice,Measure.map_apply measurable_fst MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]

/-- Converse implementation: a Borel local stop event yields the
actual clipped prefix density represented by the observation box. -/
theorem sectionStop_density (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ] (R : PhysicalReadRule S)
    (j : PhysicalTerminalSlot) :
    ∃ f : TapePrefix S j.1→ℝ≥0∞, Measurable f ∧ (∀ x,f x≤1) ∧
      physicalRuleInputSlice μ R j=μ.withDensity (f ∘ physicalPrefix j.1) := by
  obtain ⟨E,mE,hE⟩ := R.localEvent j
  let f (u : TapePrefix S j.1) := uniformReal (Prod.mk u ⁻¹' E)
  have mf : Measurable f := measurable_measure_prodMk_left mE
  refine ⟨f,mf,fun _ => (measure_mono (subset_univ _)).trans_eq measure_univ,?_⟩
  ext A mA
  rw [physicalRuleInputSlice,Measure.map_apply measurable_fst mA,Measure.restrict_apply (measurable_fst mA),
    withDensity_apply _ mA,← lintegral_indicator mA]
  have mT : MeasurableSet (Prod.fst ⁻¹' A∩R.stop j) :=
    (measurable_fst mA).inter (physicalReadRule_stop_measurable R j)
  rw [Measure.prod_apply mT]
  apply lintegral_congr
  intro x
  by_cases hx : x∈A
  · rw [indicator_of_mem hx]
    have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A∩R.stop j)=Prod.mk (physicalPrefix j.1 x) ⁻¹' E := by
      rw [hE]
      ext y
      change (x∈A ∧ (physicalPrefix j.1 x,y)∈E) ↔ (physicalPrefix j.1 x,y)∈E
      simp only [hx,true_and]
    rw [he]
    rfl
  · rw [indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A∩R.stop j)=∅ := by
      ext y
      change (x∈A ∧ (x,y)∈R.stop j) ↔ False
      simp only [hx,false_and]
    rw [he,measure_empty]

theorem physicalRuleInputSlice_cap (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (R : PhysicalReadRule S) (F : Finset PhysicalTerminalSlot) :
    (∑ j∈F,physicalRuleInputSlice μ R j)≤μ := by
  have hE : (μ.prod uniformReal).map Prod.fst=μ := Measure.fst_prod
  simp only [physicalRuleInputSlice]
  rw [← Measure.map_finset_sum measurable_fst.aemeasurable]
  apply le_trans (Measure.map_mono _ measurable_fst)
  · exact le_of_eq hE
  have hU : ∑ j∈F,(μ.prod uniformReal).restrict (R.stop j) =
      (μ.prod uniformReal).restrict (⋃ j∈F,R.stop j) := by
    ext E mE
    rw [Measure.finsetSum_apply,Measure.restrict_apply mE]
    simp_rw [Measure.restrict_apply mE]
    have he : E∩(⋃ j∈F,R.stop j)=⋃ j∈F,E∩R.stop j := by simp [inter_iUnion]
    rw [he,measure_biUnion_finset (μ := μ.prod uniformReal) (s := F) (f := fun i => E∩R.stop i) (fun _ _ _ _ h => (R.disjoint h).mono
      inter_subset_right inter_subset_right) (fun j _ => mE.inter (physicalReadRule_stop_measurable R j))]
  rw [hU]
  exact Measure.restrict_le_self

variable [StandardBorelSpace S] [Nonempty S]

theorem physicalRule_to_occupation (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (R : PhysicalReadRule S) :
    ∃ q : AdmissibleOccupation μ (fun j : PhysicalTerminalSlot => physicalPrefix j.1),
      ∀ j, occupationSlice μ (fun n : PhysicalTerminalSlot => physicalPrefix n.1) q.val j=physicalRuleInputSlice μ R j := by
  choose f mf hf he using sectionStop_density μ R
  let P (j : PhysicalTerminalSlot) := μ.map (physicalPrefix j.1)
  let q (j : PhysicalTerminalSlot) : DomBox (P j) :=
    domBoxOfMeasure _ ((P j).withDensity (f j)) (by
      apply Measure.le_iff.2
      intro E mE
      rw [withDensity_apply _ mE]
      exact (lintegral_mono (hf j)).trans_eq (by simp))
  have he' (j : PhysicalTerminalSlot) :
      occupationSlice μ (fun n : PhysicalTerminalSlot => physicalPrefix n.1) q j=physicalRuleInputSlice μ R j := by
    rw [occupationSlice,show domBoxLaw (P j) (q j)=(P j).withDensity (f j) from domBoxLaw_ofMeasure _ _ _]
    have hdom : (P j).withDensity (f j)≤P j := by
      rw [← show domBoxLaw (P j) (q j)=(P j).withDensity (f j) from domBoxLaw_ofMeasure _ _ _]
      exact domBoxLaw_le _ _
    have : IsFiniteMeasure ((P j).withDensity (f j)) := isFiniteMeasure_of_le (P j) hdom
    rw [observedLift_withDensity μ (physicalPrefix_measurable _) (f j) (mf j),← he j]
  refine ⟨⟨q,fun F => ?_⟩,he'⟩
  simp_rw [he']
  exact physicalRuleInputSlice_cap μ R F

#print axioms sectionStop_density
#print axioms physicalRule_to_occupation
#print axioms physicalRuleOutput_mass

end ActualTapePolicy
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section SeedRealization
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

noncomputable def codeSlotFunction {Z : Type*} {M : Type*} [Zero M]
    (a : PhysicalTerminalSlot→Z→M) (i : ℕ) (x : Z) : M :=
  if h : ∃ j, physicalTerminalCode j=i then a h.choose x else 0

theorem codeSlotFunction_at_code {Z : Type*} {M : Type*} [Zero M]
    (a : PhysicalTerminalSlot→Z→M) (j : PhysicalTerminalSlot) :
    codeSlotFunction a (physicalTerminalCode j)=a j := by
  have h : ∃ k,physicalTerminalCode k=physicalTerminalCode j := ⟨j,rfl⟩
  ext x
  rw [codeSlotFunction,dite_eq_left h,physicalTerminalCode_injective h.choose_spec]

theorem codeSlotFunction_measurable {Z : Type*} [MeasurableSpace Z]
    (a : PhysicalTerminalSlot→Z→ℝ≥0∞) (ma : ∀ j,Measurable (a j)) (i : ℕ) :
    Measurable (codeSlotFunction a i) := by
  by_cases h : ∃ j,physicalTerminalCode j=i
  · convert ma h.choose using 1
    funext x
    rw [codeSlotFunction,dite_eq_left h]
  · convert (measurable_const : Measurable (fun _ : Z => (0 : ℝ≥0∞))) using 1
    funext x
    rw [codeSlotFunction,dite_eq_right h]

noncomputable def codedSlotRange (n : ℕ) : Finset PhysicalTerminalSlot :=
  (Finset.range n).preimage physicalTerminalCode physicalTerminalCode_injective.injOn

theorem codeSlotFunction_sum {Z : Type*} {M : Type*} [AddCommMonoid M]
    (a : PhysicalTerminalSlot→Z→M) (n : ℕ) (x : Z) :
    (∑ i∈Finset.range n,codeSlotFunction a i x)=∑ j∈codedSlotRange n,a j x := by
  let e : PhysicalTerminalSlot ↪ ℕ := ⟨physicalTerminalCode,physicalTerminalCode_injective⟩
  have hs : (codedSlotRange n).map e⊆Finset.range n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.1 hi
    exact (Finset.mem_preimage.1 hj)
  have hq (i : ℕ) (hi : i∈Finset.range n) (hj : i∉(codedSlotRange n).map e) :
      codeSlotFunction a i x=0 := by
    have h : ¬ ∃ j,physicalTerminalCode j=i := by
      rintro ⟨j,rfl⟩
      exact hj (Finset.mem_map.2 ⟨j,Finset.mem_preimage.2 hi,rfl⟩)
    rw [codeSlotFunction,dite_eq_right h]
  rw [← Finset.sum_subset hs hq,Finset.sum_map]
  exact Finset.sum_congr rfl (fun j _ => congrFun (codeSlotFunction_at_code a j) x)

/-- Realizes every admissible occupation by actual local decisions using
one independent uniform seed, with exact joint source laws at all slots. -/
theorem occupation_to_physicalRule (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ]
    (q : AdmissibleOccupation μ (fun j : PhysicalTerminalSlot => physicalPrefix j.1)) :
    ∃ R : PhysicalReadRule S,
      ∀ j, physicalRuleInputSlice μ R j =
        occupationSlice μ (fun j : PhysicalTerminalSlot => physicalPrefix j.1) q.val j := by
  let p (j : PhysicalTerminalSlot) := physicalPrefix (S := S) j.1
  let a (j : PhysicalTerminalSlot) (x : PhysicalTape S) :=
    occupationPrefixDensity μ p q.val j (p j x)
  have ma (j : PhysicalTerminalSlot) : Measurable (a j) :=
    (occupationPrefixDensity_measurable μ p q.val j).comp (physicalPrefix_measurable j.1)
  let b := codeSlotFunction a
  have mb (i : ℕ) : Measurable (b i) := codeSlotFunction_measurable a ma i
  have cap (n : ℕ) : ∀ᵐ x ∂μ, (∑ i∈Finset.range n,b i x)≤1 := by
    simp_rw [b,codeSlotFunction_sum]
    exact occupationPrefixDensity_sum_ae_le_one μ p (fun j => physicalPrefix_measurable j.1) q (codedSlotRange n)
  let R : PhysicalReadRule S :=
    { stop := fun j => seedStopSlot b (physicalTerminalCode j)
      localEvent := by
        intro j
        apply seedStopSlot_observable (p j) b
        intro i hi
        by_cases hx : ∃ k,physicalTerminalCode k=i
        · let k := hx.choose
          have hk : physicalTerminalCode k=i := hx.choose_spec
          have le : k.1≤j.1 := by
            by_contra! h
            exact (not_le_of_gt (physicalTerminalCode_lt_of_stage_lt h)) (hk.symm ▸ hi)
          let g := occupationPrefixDensity μ p q.val k ∘ restrictTapePrefix le
          refine ⟨g,(occupationPrefixDensity_measurable μ p q.val k).comp
            (restrictTapePrefix_measurable le),?_⟩
          funext x
          change codeSlotFunction a i x=g (p j x)
          rw [codeSlotFunction,dite_eq_left hx]
          exact congrArg (occupationPrefixDensity μ p q.val k) (congrFun (physicalPrefix_factors le) x)
        · refine ⟨fun _ => 0,measurable_const,?_⟩
          funext x
          exact dite_eq_right hx
      disjoint := by
        intro i j hij
        exact seedStopSlot_disjoint b (physicalTerminalCode_injective.ne hij) }
  refine ⟨R,fun j => ?_⟩
  change ((μ.prod uniformReal).restrict (seedStopSlot b (physicalTerminalCode j))).map Prod.fst=_
  rw [seedStopSlot_source_law μ b mb cap,show b (physicalTerminalCode j)=a j from codeSlotFunction_at_code a j]
  exact (occupationSlice_eq_density μ p (fun k => physicalPrefix_measurable k.1) q.val j).symm

#print axioms occupation_to_physicalRule

end SeedRealization
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

/-- Index k represents the printed positive index k+1. -/
@[expose] noncomputable def deadlineTarget (k : ℕ) : ℝ :=
  1-(1/2 : ℝ)^(k+1)

theorem deadlineTarget_nonneg (k : ℕ) : 0≤deadlineTarget k := by
  exact sub_nonneg.mpr (pow_le_one₀ (a := (1/2 : ℝ)) (by norm_num) (by norm_num))

theorem deadlineTarget_lt_one (k : ℕ) : deadlineTarget k<1 := by
  unfold deadlineTarget
  exact sub_lt_self _ (pow_pos (by norm_num) _)

theorem deadlineTarget_tendsto_one :
    Tendsto deadlineTarget atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)<1 by norm_num)
  unfold deadlineTarget
  simpa only [Function.comp_apply,sub_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).sub (h.comp (tendsto_add_atTop_nat 1))

theorem schedule_of_increasing_measure {D : ℕ→ℝ≥0∞}
    (hD : Monotone D) (H : (⨆ n,D n)=1) :
    ∃ N : ℕ→ℕ, (∀ k,0<N k) ∧ StrictMono N ∧
      ∀ k, ENNReal.ofReal (deadlineTarget k)≤D (N k) := by
  have hr (k : ℕ) : ENNReal.ofReal (deadlineTarget k)<⨆ n,D n := by
    rw [H,← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (deadlineTarget_nonneg k)).2 (deadlineTarget_lt_one k)
  choose M hM using fun k => lt_iSup_iff.1 (hr k)
  let N : ℕ→ℕ := fun n => (Finset.range (n+1)).sup M+n+1
  have hs : ∀ n m,n≤m → (Finset.range (n+1)).sup M≤(Finset.range (m+1)).sup M := by
    intro n m h
    apply Finset.sup_mono
    exact Finset.range_subset_range.2 (Nat.succ_le_succ h)
  refine ⟨N,fun k => by simp [N],strictMono_nat_of_lt_succ (fun k => ?_),fun k => ?_⟩
  · have h := hs k (k+1) (Nat.le_succ k)
    dsimp [N]
    omega
  · have hk : M k≤(Finset.range (k+1)).sup M := Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_self k))
    exact (hM k).le.trans (hD (show M k≤N k by dsimp [N]; omega))

section ScheduledRules
variable {S : Type*} [MeasurableSpace S]

theorem physicalRuleDeadline_monotone (μ : Measure (PhysicalTape S)) (R : PhysicalReadRule S) :
    Monotone (physicalRuleDeadline μ R) := by
  intro k l h
  apply measure_mono
  intro x hx
  simp only [mem_iUnion] at hx ⊢
  obtain ⟨j,hj,hx⟩ := hx
  exact ⟨j,physicalDeadlineSlots_monotone h hj,hx⟩

theorem physicalRuleDeadline_iSup (μ : Measure (PhysicalTape S)) (R : PhysicalReadRule S) :
    (⨆ N,physicalRuleDeadline μ R N)=physicalRuleStopProbability μ R := by
  let E (N : ℕ) := ⋃ j∈physicalDeadlineSlots N,R.stop j
  have mE : Monotone E := by
    intro k l h x hx
    simp only [E,mem_iUnion] at hx ⊢
    obtain ⟨j,hj,hx⟩ := hx
    exact ⟨j,physicalDeadlineSlots_monotone h hj,hx⟩
  change (⨆ N,(μ.prod uniformReal) (E N))=(μ.prod uniformReal) (⋃ j,R.stop j)
  rw [← mE.measure_iUnion]
  congr 1
  ext x
  simp only [E,mem_iUnion]
  constructor
  · rintro ⟨N,j,_,hx⟩
    exact ⟨j,hx⟩
  · rintro ⟨j,hj⟩
    exact ⟨j.1+1,j,mem_physicalDeadlineSlots.2 le_rfl,hj⟩

theorem physicalRule_has_schedule (μ : Measure (PhysicalTape S)) (R : PhysicalReadRule S)
    (h : physicalRuleStopProbability μ R=1) :
    ∃ N : ℕ→ℕ, (∀ k,0<N k) ∧ StrictMono N ∧
      ∀ k, ENNReal.ofReal (deadlineTarget k)≤physicalRuleDeadline μ R (N k) :=
  schedule_of_increasing_measure (physicalRuleDeadline_monotone μ R)
    ((physicalRuleDeadline_iSup μ R).trans h)

end ScheduledRules

/-- The caller supplies precisely the actual countable generating algebra,
not any special choice of cylinders or another reference measure. -/
structure TapeGeneratingAlgebra (Ω : Type*) [MeasurableSpace Ω] where
  events : Set (Set Ω)
  countable : events.Countable
  measurable : ∀ s∈events,MeasurableSet s
  univ_mem : univ∈events
  compl_mem : ∀ s∈events,sᶜ∈events
  inter_mem : ∀ s∈events,∀ t∈events,s∩t∈events
  generates : ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom events

theorem dominated_on_algebra_eq_probability {Ω : Type*} [MeasurableSpace Ω]
    (A : TapeGeneratingAlgebra Ω) (ρ ν : Measure Ω) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (h : ∀ s∈A.events,ρ s≤ν s) : ρ=ν := by
  have e (s : Set Ω) (hs : s∈A.events) : ρ s=ν s := by
    apply (h s hs).antisymm
    have hsum : ν s + ν sᶜ = ρ s+ρ sᶜ := by
      rw [measure_add_measure_compl (A.measurable s hs),measure_add_measure_compl (A.measurable s hs),
        measure_univ,measure_univ]
    apply (ENNReal.add_le_add_iff_left (a := ρ (sᶜ)) (measure_ne_top _ _)).1
    rw [add_comm (ρ (sᶜ)) (ν s),add_comm (ρ (sᶜ)) (ρ s),← hsum]
    exact add_le_add_right (h _ (A.compl_mem s hs)) _
  exact Measure.ext_of_generateFrom_of_iUnion A.events (fun _ : ℕ => univ) A.generates
    (fun s hs t ht _ => A.inter_mem s hs t ht) (by exact iUnion_const (ι := ℕ) _)
    (fun _ => A.univ_mem) (fun _ => measure_ne_top _ _) e

section ScheduledOccupation
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

abbrev tapeObservation (S : Type*) (j : PhysicalTerminalSlot) := TapePrefix S j.1
abbrev tapeRead (S : Type*) (j : PhysicalTerminalSlot) (x : PhysicalTape S) := physicalPrefix j.1 x
abbrev tapeMoves (S : Type*) (j : PhysicalTerminalSlot) (x : PhysicalTape S) := physicalPermuteTape j x

theorem rule_slot_output_deadline (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ]
    (q : AdmissibleOccupation μ (tapeRead S)) (R : PhysicalReadRule S)
    (h : ∀ j, physicalRuleInputSlice μ R j=occupationSlice μ (tapeRead S) q.val j) :
    physicalRuleOutput μ R=occupationOutput μ (tapeRead S) (tapeMoves S) q.val ∧
      ∀ N,physicalRuleDeadline μ R N=occupationDeadline μ (tapeRead S) (physicalDeadlineSlots N) q.val := by
  constructor
  · simp only [physicalRuleOutput,occupationOutput,h]
  · intro N
    simp only [physicalRuleDeadline_finite_sum,occupationDeadline,h]

theorem scheduledOccupation_realizes (μ ν : Measure (PhysicalTape S))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : TapeGeneratingAlgebra (PhysicalTape S))
    (N : ℕ→ℕ) (q : AdmissibleOccupation μ (tapeRead S))
    (hD : ∀ k, ENNReal.ofReal (deadlineTarget k)≤occupationDeadline μ (tapeRead S)
      (physicalDeadlineSlots (N k)) q.val)
    (hE : ∀ s∈A.events,occupationOutput μ (tapeRead S) (tapeMoves S) q.val s≤ν s) :
    ∃ R : PhysicalReadRule S,physicalRuleOutput μ R=ν ∧ physicalRuleStopProbability μ R=1 ∧
      ∀ k, ENNReal.ofReal (deadlineTarget k)≤physicalRuleDeadline μ R (N k) := by
  obtain ⟨R,hR⟩ := occupation_to_physicalRule μ q
  obtain ⟨hOut,hDead⟩ := rule_slot_output_deadline μ q R hR
  have hu : physicalRuleStopProbability μ R≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have hD' (k : ℕ) : ENNReal.ofReal (deadlineTarget k)≤physicalRuleDeadline μ R (N k) := hDead _ ▸ hD k
  have hl : ∀ k, deadlineTarget k≤(physicalRuleStopProbability μ R).toReal := by
    intro k
    apply (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hu)).1
    exact (hD' k).trans (physicalRuleDeadline_iSup μ R ▸ le_iSup (physicalRuleDeadline μ R) (N k))
  have ht : 1≤(physicalRuleStopProbability μ R).toReal :=
    le_of_tendsto deadlineTarget_tendsto_one (Eventually.of_forall hl)
  have hstop : physicalRuleStopProbability μ R=1 := by
    have hb := ENNReal.toReal_mono ENNReal.one_ne_top hu
    have eq := ht.antisymm' (by simpa only [ENNReal.toReal_one] using hb)
    exact ((ENNReal.toReal_eq_toReal_iff _ 1).1 (by simpa only [ENNReal.toReal_one] using eq)).resolve_right (by simp)
  have hp : IsProbabilityMeasure (physicalRuleOutput μ R) :=
    ⟨(physicalRuleOutput_mass μ R).trans hstop⟩
  let _ := hp
  refine ⟨R,dominated_on_algebra_eq_probability A _ ν ?_,hstop,hD'⟩
  intro s hs
  rw [hOut]
  exact hE s hs

#print axioms physicalRule_has_schedule
#print axioms scheduledOccupation_realizes

end ScheduledOccupation
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section ConditionalPayoff
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [StandardBorelSpace Ω] [Nonempty Ω]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem integrable_of_measurable_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω→ℝ) (mf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖≤B) : Integrable f μ :=
  (integrable_const B).mono' mf.aestronglyMeasurable (Eventually.of_forall hB)

noncomputable def conditionalPayoff (μ : Measure Ω) (p : Ω→A) (f : Ω→ℝ) (a : A) : ℝ :=
  ∫ x,f x ∂stdCondKernel (observationLaw μ p) a

theorem conditionalPayoff_measurable (μ : Measure Ω) (p : Ω→A) (f : Ω→ℝ) (mf : Measurable f) :
    Measurable (conditionalPayoff μ p f) :=
  mf.stronglyMeasurable.integral_kernel.measurable

theorem conditionalPayoff_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (p : Ω→A) (f : Ω→ℝ) {B : ℝ} (hB : ∀ x, ‖f x‖≤B) (a : A) :
    ‖conditionalPayoff μ p f a‖≤B := by
  dsimp [conditionalPayoff]
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one,Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := stdCondKernel (observationLaw μ p) a)
      (Eventually.of_forall hB))

theorem conditionalPayoff_nonneg (μ : Measure Ω) (p : Ω→A)
    (f : Ω→ℝ) (hf : ∀ x,0≤f x) (a : A) :
    0≤conditionalPayoff μ p f a := by
  unfold conditionalPayoff
  exact integral_nonneg hf

theorem conditionalPayoff_read (μ : Measure Ω) [IsFiniteMeasure μ] (p : Ω→A)
    (q : Measure A) [IsFiniteMeasure q] (f : Ω→ℝ) (mf : Measurable f)
    {B : ℝ} (hB : ∀ x,‖f x‖≤B) :
    (∫ x,f x ∂observedLift μ p q)=∫ a,conditionalPayoff μ p f a ∂q := by
  let κ := stdCondKernel (observationLaw μ p)
  change (∫ x,f x ∂(q ⊗ₘ κ).map Prod.snd)=∫ a,conditionalPayoff μ p f a ∂q
  rw [integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable]
  exact Measure.integral_compProd (integrable_of_measurable_bound _ _ (mf.comp measurable_snd)
    (fun z => hB z.2))

/-- Conditional expectation against the genuine original prior on
every saturated prefix sublaw; no change of reference. -/
theorem conditionalPayoff_test (μ : Measure Ω) [IsFiniteMeasure μ] {p : Ω→A}
    (mp : Measurable p) (w : A→ℝ≥0∞) (mw : Measurable w)
    [IsFiniteMeasure ((μ.map p).withDensity w)]
    (f : Ω→ℝ) (mf : Measurable f) {B : ℝ} (hB : ∀ x,‖f x‖≤B) :
    (∫ x,f x ∂μ.withDensity (w∘p))=
      ∫ x,conditionalPayoff μ p f (p x) ∂μ.withDensity (w∘p) := by
  have e := observedLift_withDensity μ mp w mw
  calc
    _=∫ a,conditionalPayoff μ p f a ∂(μ.map p).withDensity w := by
      rw [← e]
      exact conditionalPayoff_read μ p _ f mf hB
    _=∫ x,conditionalPayoff μ p f (p x) ∂μ.withDensity (w∘p) := by
      have eq : (μ.withDensity (w∘p)).map p=(μ.map p).withDensity w := by
        ext E mE
        rw [Measure.map_apply mp mE,withDensity_apply _ (mp mE),withDensity_apply _ mE,
          ← lintegral_indicator (mp mE),← lintegral_indicator mE,
          lintegral_map (mw.indicator mE) mp]
        apply lintegral_congr
        intro x
        by_cases hx : p x∈E <;> simp [hx,Function.comp_apply]
      rw [← eq,integral_map mp.aemeasurable
        (conditionalPayoff_measurable μ p f mf).aestronglyMeasurable]

#print axioms conditionalPayoff_test

end ConditionalPayoff
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

theorem measure_smul_mono {W : Type*} [MeasurableSpace W] (c : ℝ≥0∞) {u v : Measure W} (h : u≤v) :
    c • u≤c • v := by
  intro E
  simp only [Measure.smul_apply,smul_eq_mul]
  gcongr

section Mixing
variable {Ω J : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {A : J→Type*} [∀ j, MeasurableSpace (A j)]

/-- Mixing is performed in the actual fixed observation marginals,
so preserves every finite simultaneous source budget. -/
theorem occupation_mix (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j,Ω→A j)
    (x y : AdmissibleOccupation μ p) (a b : ℝ≥0∞) (h : a+b=1) :
    ∃ z : AdmissibleOccupation μ p, ∀ j,
      occupationSlice μ p z.val j=a • occupationSlice μ p x.val j+b • occupationSlice μ p y.val j := by
  have haz : a≠∞ := ((ENNReal.add_lt_top.1 (h ▸ ENNReal.one_lt_top)).1).ne
  have hbz : b≠∞ := ((ENNReal.add_lt_top.1 (h ▸ ENNReal.one_lt_top)).2).ne
  let r (j : J) := μ.map (p j)
  let xj (j : J) := domBoxLaw (r j) (x.val j)
  let yj (j : J) := domBoxLaw (r j) (y.val j)
  have hcap (j : J) : a • xj j + b • yj j≤r j := by
    apply (add_le_add (measure_smul_mono a (domBoxLaw_le _ (x.val j)))
      (measure_smul_mono b (domBoxLaw_le _ (y.val j)))).trans
    rw [← add_smul,h,one_smul]
  let z (j : J) := domBoxOfMeasure (r j) (a • xj j+b • yj j) (hcap j)
  have hz (j : J) : occupationSlice μ p z j=a • occupationSlice μ p x.val j+
      b • occupationSlice μ p y.val j := by
    rw [occupationSlice,show domBoxLaw (r j) (z j)=a • xj j+b • yj j from domBoxLaw_ofMeasure _ _ _]
    let _ : IsFiniteMeasure (xj j) := isFiniteMeasure_of_le _ (domBoxLaw_le _ _)
    let _ : IsFiniteMeasure (yj j) := isFiniteMeasure_of_le _ (domBoxLaw_le _ _)
    let _ : IsFiniteMeasure (a • xj j) := ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top haz.lt_top (measure_lt_top _ _)⟩
    let _ : IsFiniteMeasure (b • yj j) := ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top hbz.lt_top (measure_lt_top _ _)⟩
    ext E mE
    change observedLift μ (p j) (a • xj j+b • yj j) E=
      (a • observedLift μ (p j) (xj j)+b • observedLift μ (p j) (yj j)) E
    rw [show observedLift μ (p j) (a • xj j+b • yj j) E=_
      from observedLift_apply μ (p j) _ ⟨E,mE⟩,
      lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
      Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
    congr 2 <;> exact (observedLift_apply μ (p j) _ ⟨E,mE⟩).symm
  refine ⟨⟨z,fun F => ?_⟩,hz⟩
  simp_rw [hz,Finset.sum_add_distrib,← Finset.smul_sum]
  apply (add_le_add (measure_smul_mono a (x.property F))
    (measure_smul_mono b (y.property F))).trans
  rw [← add_smul,h,one_smul]

theorem occupation_mixed_deadline_output (μ : Measure Ω) [IsFiniteMeasure μ] (p : ∀ j,Ω→A j)
    (x y z : AdmissibleOccupation μ p) (a b : ℝ≥0∞)
    (hz : ∀ j,occupationSlice μ p z.val j=a • occupationSlice μ p x.val j+b • occupationSlice μ p y.val j)
    (u : J→Ω→Ω) (mu : ∀ j,Measurable (u j)) :
    (∀ F, occupationDeadline μ p F z.val=a*occupationDeadline μ p F x.val+
      b*occupationDeadline μ p F y.val) ∧
    (∀ E : TestedEvent Ω, occupationOutput μ p u z.val E.val=
      a*occupationOutput μ p u x.val E.val+b*occupationOutput μ p u y.val E.val) := by
  constructor
  · intro F
    simp only [occupationDeadline,hz,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      Finset.sum_add_distrib,Finset.mul_sum]
  · intro E
    simp only [occupationOutput,Measure.sum_apply _ E.property,Measure.map_apply (mu _) E.property,
      hz,Measure.add_apply,Measure.smul_apply,smul_eq_mul,ENNReal.tsum_add,ENNReal.tsum_mul_left]

#print axioms occupation_mix
#print axioms occupation_mixed_deadline_output

end Mixing
end InvariantsUniversality.Transport.FiniteReads
namespace InvariantsUniversality.Transport.FiniteReads
open Set Function
open scoped BigOperators Classical

variable {I : Type*} [Fintype I]

def UnitQuotaCube (I : Type*) : Set (I→ℝ) := {x | ∀ i,0≤x i ∧ x i≤1}

/-- A failed finite quota list has a *nonnegative rational* price
separator. Rationality is certified with strict room to spare and
does not assume any marginal, score, or target is rational. -/
theorem rational_nonnegative_downward_separator
    (D : Set (I→ℝ)) (hD : IsClosed D) (hC : Convex ℝ D)
    (hU : D⊆UnitQuotaCube I)
    (hDown : ∀ x∈D, ∀ y∈UnitQuotaCube I, y≤x → y∈D)
    (t : I→ℝ) (ht : t∈UnitQuotaCube I) (hN : t∉D) :
    ∃ w : I→ℚ, (∀ i,0≤w i) ∧
      ∀ x∈D, (∑ i,(w i : ℝ)*x i)<∑ i,(w i : ℝ)*t i := by
  classical
  obtain ⟨f,u,hf,hft⟩ := geometric_hahn_banach_closed_point hC hD hN
  let c (i : I) := f (Pi.single i (1:ℝ))
  let a (i : I) := max (c i) 0
  have ha (i : I) : 0≤a i := le_max_right _ _
  have hRepr (x : I→ℝ) : f x=∑ i,c i*x i := by
    have hx := LinearMap.sum_single_apply (fun _ : I => ℝ) x
    nth_rw 1 [← hx]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hS : Pi.single i (x i)=x i • Pi.single i (1:ℝ) := by
      ext j
      by_cases e : i=j <;> simp [e]
    rw [hS,map_smul,smul_eq_mul,mul_comm]
  have hT : u<∑ i,a i*t i := by
    rw [hRepr t] at hft
    apply hft.trans_le
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (ht i).1)
  have hD' (x : I→ℝ) (hx : x∈D) : (∑ i,a i*x i)<u := by
    let y (i : I) := if 0≤c i then x i else 0
    have hy : y∈UnitQuotaCube I := by
      intro i
      by_cases h : 0≤c i
      · simpa only [y,ite_eq_left h] using hU hx i
      · simp [y,h]
    have hYX : y≤x := by
      intro i
      by_cases h : 0≤c i
      · simp [y,h]
      · simpa only [y,ite_eq_right h] using (hU hx i).1
    have h := hf y (hDown x hx y hy hYX)
    rw [hRepr] at h
    have he : (∑ i,c i*y i)=∑ i,a i*x i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hh : 0≤c i
      · rw [show y i=x i from ite_eq_left hh,show a i=c i from max_eq_left hh]
      · rw [show y i=0 from ite_eq_right hh,show a i=0 from max_eq_right (le_of_not_ge hh)]
        simp
    rwa [he] at h
  let g := (∑ i,a i*t i)-u
  have hg : 0<g := sub_pos.mpr hT
  let e := g/((Fintype.card I : ℝ)+1)
  have he : 0<e := div_pos hg (by positivity)
  have hSmall : (Fintype.card I : ℝ)*e<g := by
    change (Fintype.card I : ℝ)*(g/((Fintype.card I : ℝ)+1))<g
    rw [← mul_div_assoc,mul_comm (Fintype.card I : ℝ) g,
      mul_div_assoc]
    exact (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hg).trans_eq (mul_one _)
  choose w hL hR using fun i => exists_rat_btwn (lt_add_of_pos_right (a i) he)
  refine ⟨w,fun i => by exact_mod_cast (ha i).trans (hL i).le,?_⟩
  intro x hx
  have step (i : I) :
      (w i : ℝ)*x i≤a i*x i+e := by
    calc
      _ ≤ (a i+e)*x i := mul_le_mul_of_nonneg_right (hR i).le (hU hx i).1
      _ = a i*x i+e*x i := by ring
      _ ≤ _ := by
        have th := mul_le_mul_of_nonneg_left (hU hx i).2 he.le
        rw [mul_one] at th
        exact add_le_add le_rfl th
  calc
    _ ≤ ∑ i,(a i*x i+e) := Finset.sum_le_sum (fun i _ => step i)
    _ = (∑ i,a i*x i)+(Fintype.card I : ℝ)*e := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ < u+g := add_lt_add (hD' x hx) hSmall
    _ = ∑ i,a i*t i := by dsimp only [g]; ring
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hL i).le (ht i).1)

#print axioms rational_nonnegative_downward_separator

end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open Set Function
open scoped BigOperators Classical Topology

theorem unitQuotaCube_compact (I : Type*) : IsCompact (UnitQuotaCube I) := by
  have e : UnitQuotaCube I=Set.pi univ (fun _ : I => Icc (0:ℝ) 1) := by
    ext x
    change (∀ i,0≤x i ∧ x i≤1) ↔ ∀ i∈(univ : Set I), 0≤x i ∧ x i≤1
    simp only [mem_univ,true_implies]
  rw [e]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

/-- All real upper semicontinuous score constraints under a common
compact tape policy, tested by finitely many *rational* prices.
Only the measurable register mixer is assumed, not a locally convex
topology on the domain of physical policies. -/
theorem finite_rational_prices_suffice
    {K Q : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : Q→K→ℝ) (t : Q→ℝ)
    (hf : ∀ i, UpperSemicontinuous (f i))
    (hB : ∀ i x,0≤f i x ∧ f i x≤1)
    (hT : ∀ i,0≤t i∧t i≤1)
    (mix : ∀ x y : K, ∀ a b : ℝ, 0≤a → 0≤b → a+b=1 →
      ∃ z : K, ∀ i, f i z=a*f i x+b*f i y)
    (hPrice : ∀ F : Finset Q, ∀ w : F→ℚ, (∀ i,0≤w i) →
      ∃ x : K, (∑ i : F,(w i : ℝ)*t i.val)≤∑ i : F,(w i : ℝ)*f i.val x) :
    ∃ x : K, ∀ i,t i≤f i x := by
  classical
  let C (i : Q) := {x : K | t i≤f i x}
  have hC (i : Q) : IsClosed (C i) := (hf i).isClosed_preimage (t i)
  have hF (F : Finset Q) : (⋂ i∈F,C i).Nonempty := by
    let P := {z : K×(F→ℝ) | z.2∈UnitQuotaCube F ∧ ∀ i : F,z.2 i≤f i.val z.1}
    let D := Prod.snd '' P
    let b (i : F) := t i.val
    have hb : b∈UnitQuotaCube F := fun i => hT i.val
    have hClose : IsClosed (⋂ i : F,{z : K×(F→ℝ) | z.2 i≤f i.val z.1}) := by
      apply isClosed_iInter
      intro i
      let g (z : K×(F→ℝ)) := (z.1,z.2 i)
      have mg : Continuous g := continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
      have hg : IsClosed {y : K×ℝ | y.2≤f i.val y.1} := (hf i.val).IsClosed_hypograph
      exact hg.preimage mg
    have hP : IsCompact P := by
      have e : P=(univ.prod (UnitQuotaCube F)) ∩ ⋂ i : F,{z : K×(F→ℝ) | z.2 i≤f i.val z.1} := by
        ext z
        constructor
        · rintro ⟨h,h'⟩
          exact ⟨⟨mem_univ _,h⟩,mem_iInter.2 h'⟩
        · intro h
          exact ⟨h.1.2,fun i => mem_iInter.1 h.2 i⟩
      rw [e]
      exact (isCompact_univ.prod (unitQuotaCube_compact F)).inter_right hClose
    have hD : IsClosed D := (hP.image continuous_snd).isClosed
    have hUC : D⊆UnitQuotaCube F := by rintro _ ⟨z,hz,rfl⟩; exact hz.1
    have hDown (x : F→ℝ) (hx : x∈D) (y : F→ℝ) (hy : y∈UnitQuotaCube F) (h : y≤x) :
        y∈D := by
      obtain ⟨⟨k,v⟩,hv,rfl⟩ := hx
      exact ⟨(k,y),⟨hy,fun i => (h i).trans (hv.2 i)⟩,rfl⟩
    have hConv : Convex ℝ D := by
      intro x hx y hy a b ha hb hab
      obtain ⟨⟨k,v⟩,hv,rfl⟩ := hx
      obtain ⟨⟨k',v'⟩,hv',rfl⟩ := hy
      obtain ⟨z,hz⟩ := mix k k' a b ha hb hab
      refine ⟨(z,a • v+b • v'),⟨?_,?_⟩,rfl⟩
      · intro i
        change 0≤a*v i+b*v' i ∧ a*v i+b*v' i≤1
        refine ⟨add_nonneg (mul_nonneg ha (hv.1 i).1) (mul_nonneg hb (hv'.1 i).1),?_⟩
        calc
          _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left (hv.1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hv'.1 i).2 hb)
          _=1 := by rw [mul_one,mul_one,hab]
      · intro i
        change a*v i+b*v' i≤f i.val z
        rw [hz i.val]
        exact add_le_add (mul_le_mul_of_nonneg_left (hv.2 i) ha)
          (mul_le_mul_of_nonneg_left (hv'.2 i) hb)
    have hOk : b∈D := by
      by_contra h
      obtain ⟨w,hw,hh⟩ := rational_nonnegative_downward_separator D hD hConv hUC hDown b hb h
      obtain ⟨x,hx⟩ := hPrice F w hw
      let y (i : F) := f i.val x
      have hy : y∈D := ⟨(x,y),⟨fun i => hB i.val x,fun _ => le_rfl⟩,rfl⟩
      exact (not_lt_of_ge hx) (hh y hy)
    obtain ⟨⟨x,v⟩,hx,eq⟩ := hOk
    refine ⟨x,mem_iInter.2 (fun i => mem_iInter.2 (fun hi => ?_))⟩
    have h := hx.2 ⟨i,hi⟩
    change v ⟨i,hi⟩≤f i x at h
    change v=b at eq
    rw [eq] at h
    exact h
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty hC hF
  exact ⟨x,fun i => mem_iInter.1 hx i⟩

#print axioms finite_rational_prices_suffice

end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section JointSchedulePrices
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

abbrev TapeOccupation (S : Type*) [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ] :=
  AdmissibleOccupation μ (tapeRead S)

abbrev TapeQuota (A : TapeGeneratingAlgebra (PhysicalTape S)) := ℕ ⊕ A.events

noncomputable def deadlineScore (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ] (N : ℕ)
    (q : TapeOccupation S μ) : ℝ :=
  (occupationDeadline μ (tapeRead S) (physicalDeadlineSlots N) q.val).toReal

noncomputable def outputScore (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (E : Set (PhysicalTape S)) (q : TapeOccupation S μ) : ℝ :=
  (occupationOutput μ (tapeRead S) (tapeMoves S) q.val E).toReal

noncomputable def tapeQuotaScore (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (A : TapeGeneratingAlgebra (PhysicalTape S)) (N : ℕ→ℕ) (i : TapeQuota A)
    (q : TapeOccupation S μ) : ℝ :=
  match i with
  | .inl k => deadlineScore μ (N k) q
  | .inr E => 1-outputScore μ E.val q

noncomputable def tapeQuotaTarget (ν : Measure (PhysicalTape S))
    (A : TapeGeneratingAlgebra (PhysicalTape S)) (i : TapeQuota A) : ℝ :=
  match i with
  | .inl k => deadlineTarget k
  | .inr E => 1-(ν E.val).toReal

theorem finiteOutput_le_one (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ]
    (q : TapeOccupation S μ) (E : Set (PhysicalTape S)) :
    occupationOutput μ (tapeRead S) (tapeMoves S) q.val E≤1 :=
  (measure_mono (subset_univ _)).trans ((occupationOutput_mass_le μ (tapeRead S) (tapeMoves S)
    physicalPermuteTape_measurable q).trans_eq measure_univ)

theorem finiteDeadline_le_one (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ]
    (q : TapeOccupation S μ) (N : ℕ) :
    occupationDeadline μ (tapeRead S) (physicalDeadlineSlots N) q.val≤1 :=
  (occupationDeadline_le μ (tapeRead S) _ q).trans_eq measure_univ

theorem tapeQuotaScore_bounds (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ]
    (A : TapeGeneratingAlgebra (PhysicalTape S)) (N : ℕ→ℕ) (i : TapeQuota A)
    (q : TapeOccupation S μ) : 0≤tapeQuotaScore μ A N i q ∧ tapeQuotaScore μ A N i q≤1 := by
  cases i with
  | inl k =>
    exact ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
      (finiteDeadline_le_one μ q (N k))).trans_eq ENNReal.toReal_one⟩
  | inr E =>
    have h := (ENNReal.toReal_mono ENNReal.one_ne_top (finiteOutput_le_one μ q E.val)).trans_eq
      ENNReal.toReal_one
    exact ⟨sub_nonneg.mpr h,sub_le_self _ ENNReal.toReal_nonneg⟩

omit [StandardBorelSpace S] [Nonempty S] in
theorem tapeQuotaTarget_bounds (ν : Measure (PhysicalTape S)) [IsProbabilityMeasure ν]
    (A : TapeGeneratingAlgebra (PhysicalTape S)) (i : TapeQuota A) :
    0≤tapeQuotaTarget ν A i ∧ tapeQuotaTarget ν A i≤1 := by
  cases i with
  | inl k => exact ⟨deadlineTarget_nonneg k,(deadlineTarget_lt_one k).le⟩
  | inr E =>
    have h := (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := E.val))).trans_eq
      ENNReal.toReal_one
    exact ⟨sub_nonneg.mpr h,sub_le_self _ ENNReal.toReal_nonneg⟩

theorem tapeQuotaScore_usc (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ]
    (A : TapeGeneratingAlgebra (PhysicalTape S)) (N : ℕ→ℕ) (i : TapeQuota A) :
    UpperSemicontinuous (tapeQuotaScore μ A N i) := by
  cases i with
  | inl k =>
    apply Continuous.upperSemicontinuous
    exact ENNReal.continuousOn_toReal.comp_continuous
      ((occupationDeadline_continuous μ (tapeRead S) _).comp continuous_subtype_val)
      (fun q => ne_top_of_le_ne_top ENNReal.one_ne_top (finiteDeadline_le_one μ q (N k)))
  | inr E =>
    apply upperSemicontinuous_iff_isClosed_preimage.2
    intro y
    let νz (q : TapeOccupation S μ) := occupationOutput μ (tapeRead S) (tapeMoves S) q.val E.val
    by_cases hy : 0≤1-y
    · have e : (tapeQuotaScore μ A N (.inr E)) ⁻¹' Ici y=
          νz ⁻¹' Iic (ENNReal.ofReal (1-y)) := by
        ext q
        change y≤1-(νz q).toReal ↔ νz q≤ENNReal.ofReal (1-y)
        rw [← ENNReal.toReal_le_toReal
          (ne_top_of_le_ne_top ENNReal.one_ne_top (finiteOutput_le_one μ q E.val)) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hy]
        constructor <;> intro h <;> linarith
      rw [e]
      exact ((lowerSemicontinuous_iff_isClosed_preimage.1
        (occupationOutput_eval_lsc μ (tapeRead S) (tapeMoves S) physicalPermuteTape_measurable
          ⟨E.val,A.measurable E.val E.property⟩)) _).preimage continuous_subtype_val
    · have e : (tapeQuotaScore μ A N (.inr E)) ⁻¹' Ici y=∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro q hq
        have hh := (tapeQuotaScore_bounds μ A N (.inr E) q).2
        change y≤tapeQuotaScore μ A N (.inr E) q at hq
        linarith
      rw [e]
      exact isClosed_empty

theorem tapeQuotaScore_mix (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ]
    (A : TapeGeneratingAlgebra (PhysicalTape S)) (N : ℕ→ℕ)
    (x y : TapeOccupation S μ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hs : a+b=1) :
    ∃ z : TapeOccupation S μ,∀ i,tapeQuotaScore μ A N i z=
      a*tapeQuotaScore μ A N i x+b*tapeQuotaScore μ A N i y := by
  let aa := ENNReal.ofReal a
  let bb := ENNReal.ofReal b
  have hS : aa+bb=1 := by rw [← ENNReal.ofReal_add ha hb,hs,ENNReal.ofReal_one]
  obtain ⟨z,hz⟩ := occupation_mix μ (tapeRead S) x y aa bb hS
  obtain ⟨hD,hR⟩ := occupation_mixed_deadline_output μ (tapeRead S) x y z aa bb hz
    (tapeMoves S) physicalPermuteTape_measurable
  have h (u v : ℝ≥0∞) (hu : u≤1) (hv : v≤1) :
      (aa*u+bb*v).toReal=a*u.toReal+b*v.toReal := by
    rw [ENNReal.toReal_add,
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
    · exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hu.trans_lt ENNReal.one_lt_top)).ne
    · exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hv.trans_lt ENNReal.one_lt_top)).ne
  refine ⟨z,fun i => ?_⟩
  cases i with
  | inl k =>
    change deadlineScore μ (N k) z=a*deadlineScore μ (N k) x+b*deadlineScore μ (N k) y
    unfold deadlineScore
    rw [hD,h _ _ (finiteDeadline_le_one μ x _) (finiteDeadline_le_one μ y _)]
  | inr E =>
    change 1-outputScore μ E.val z=a*(1-outputScore μ E.val x)+b*(1-outputScore μ E.val y)
    unfold outputScore
    rw [hR ⟨E.val,A.measurable E.val E.property⟩,
      h _ _ (finiteOutput_le_one μ x _) (finiteOutput_le_one μ y _)]
    linear_combination -hs

def ScheduledPriceFeasible (μ ν : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (A : TapeGeneratingAlgebra (PhysicalTape S)) (N : ℕ→ℕ) : Prop :=
  ∀ F : Finset (TapeQuota A),∀ w : F→ℚ,(∀ i,0≤w i) →
    ∃ q : TapeOccupation S μ,
      (∑ i : F,(w i : ℝ)*tapeQuotaTarget ν A i.val)≤
        ∑ i : F,(w i : ℝ)*tapeQuotaScore μ A N i.val q

/-- Exact rational-price feasibility, with the upper output quotas
converted back to the actual output law on all Borel sets. -/
theorem scheduled_price_feasible_iff_rule (μ ν : Measure (PhysicalTape S))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : TapeGeneratingAlgebra (PhysicalTape S)) (N : ℕ→ℕ) :
    ScheduledPriceFeasible μ ν A N ↔ ∃ R : PhysicalReadRule S,
      physicalRuleOutput μ R=ν ∧ physicalRuleStopProbability μ R=1 ∧
      ∀ k,ENNReal.ofReal (deadlineTarget k)≤physicalRuleDeadline μ R (N k) := by
  constructor
  · intro hp
    let _ : CompactSpace (TapeOccupation S μ) :=
      isCompact_iff_compactSpace.mp (admissibleOccupation_compact μ (tapeRead S))
    obtain ⟨q,hq⟩ := finite_rational_prices_suffice (tapeQuotaScore μ A N) (tapeQuotaTarget ν A)
      (tapeQuotaScore_usc μ A N) (tapeQuotaScore_bounds μ A N)
      (tapeQuotaTarget_bounds ν A) (tapeQuotaScore_mix μ A N) hp
    apply scheduledOccupation_realizes μ ν A N q
    · intro k
      exact (ENNReal.ofReal_le_iff_le_toReal ((finiteDeadline_le_one μ q _).trans_lt ENNReal.one_lt_top).ne).2
        (hq (.inl k))
    · intro E hE
      have data : 1-(ν E).toReal≤1-outputScore μ E q := hq (.inr ⟨E,hE⟩)
      exact (ENNReal.toReal_le_toReal ((finiteOutput_le_one μ q E).trans_lt ENNReal.one_lt_top).ne
        (measure_ne_top _ _)).1 (by unfold outputScore at data; linarith)
  · rintro ⟨R,hO,_,hD⟩ F w hw
    obtain ⟨q,hq⟩ := physicalRule_to_occupation μ R
    obtain ⟨eqO,eqD⟩ := rule_slot_output_deadline μ q R (fun j => (hq j).symm)
    refine ⟨q,Finset.sum_le_sum (fun i _ => ?_)⟩
    have ww : 0≤(w i:ℝ) := by exact_mod_cast hw i
    apply mul_le_mul_of_nonneg_left _ ww
    cases he : i.val with
    | inl k =>
      change deadlineTarget k≤deadlineScore μ (N k) q
      apply (ENNReal.ofReal_le_iff_le_toReal ((finiteDeadline_le_one μ q _).trans_lt ENNReal.one_lt_top).ne).1
      exact eqD _ ▸ hD k
    | inr E =>
      change 1-(ν E.val).toReal≤1-outputScore μ E.val q
      rw [outputScore,← eqO,hO]

#print axioms scheduled_price_feasible_iff_rule

end JointSchedulePrices
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section BellmanRecursion
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- "None" is continuing, and "some σ" is the true σ-permutation of
the prefix with the entire unobserved suffix fixed. -/
noncomputable def branchPayoff (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) (j : Option (PrefixPermutation n))
    (z : TapePrefix S n) : ℝ :=
  match j with
  | none => conditionalPayoff μ (physicalPrefix n) next z
  | some u => b n-conditionalPayoff μ (physicalPrefix n) (c∘physicalPermuteTape ⟨n,u⟩) z

noncomputable def bellmanPrefix (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) : TapePrefix S n→ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (branchPayoff μ b c next n)

noncomputable def bellmanStep (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) (x : PhysicalTape S) : ℝ :=
  bellmanPrefix μ b c next n (physicalPrefix n x)

theorem branchPayoff_measurable (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) (j : Option (PrefixPermutation n))
    (mc : Measurable c) (mnext : Measurable next) : Measurable (branchPayoff μ b c next n j) := by
  cases j with
  | none => exact conditionalPayoff_measurable _ _ _ mnext
  | some u =>
    exact measurable_const.sub (conditionalPayoff_measurable _ _ _ (mc.comp (physicalPermuteTape_measurable ⟨n,u⟩)))

theorem bellmanPrefix_measurable (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) (mc : Measurable c) (mnext : Measurable next) :
    Measurable (bellmanPrefix μ b c next n) :=
  Finset.measurable_sup' Finset.univ_nonempty (fun j _ => branchPayoff_measurable μ b c next n j mc mnext)

theorem bellmanStep_measurable (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) (mc : Measurable c) (mnext : Measurable next) :
    Measurable (bellmanStep μ b c next n) :=
  (bellmanPrefix_measurable μ b c next n mc mnext).comp (physicalPrefix_measurable n)

theorem branchPayoff_le_bellmanPrefix (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) (j : Option (PrefixPermutation n)) (z : TapePrefix S n) :
    branchPayoff μ b c next n j z≤bellmanPrefix μ b c next n z := by
  unfold bellmanPrefix
  rw [Finset.sup'_apply]
  exact Finset.le_sup' (branchPayoff μ b c next n · z) (Finset.mem_univ j)

theorem bellmanPrefix_attained (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) (z : TapePrefix S n) :
    ∃ j, branchPayoff μ b c next n j z=bellmanPrefix μ b c next n z := by
  unfold bellmanPrefix
  rw [Finset.sup'_apply]
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (branchPayoff μ b c next n · z)
  exact ⟨j,hj.symm⟩

theorem bellmanStep_bound (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ] (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) (B : ℝ) (hb : b n≤B)
    (hc : ∀ x,0≤c x) (hn : ∀ x,0≤next x ∧ next x≤B) (x : PhysicalTape S) :
    0≤bellmanStep μ b c next n x ∧ bellmanStep μ b c next n x≤B := by
  change 0≤bellmanPrefix μ b c next n (physicalPrefix n x) ∧
    bellmanPrefix μ b c next n (physicalPrefix n x)≤B
  refine ⟨(conditionalPayoff_nonneg μ _ _ (fun x => (hn x).1) _).trans
    (branchPayoff_le_bellmanPrefix μ b c next n none _),?_⟩
  obtain ⟨j,hj⟩ := bellmanPrefix_attained μ b c next n (physicalPrefix n x)
  rw [← hj]
  cases j with
  | none =>
    have ht := conditionalPayoff_bound μ (physicalPrefix n) next (fun x =>
      (Real.norm_of_nonneg (hn x).1).trans_le (hn x).2) (physicalPrefix n x)
    change conditionalPayoff μ (physicalPrefix n) next (physicalPrefix n x)≤B
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ht)
  | some u =>
    exact (sub_le_self _ (conditionalPayoff_nonneg μ (physicalPrefix n)
      (c∘physicalPermuteTape ⟨n,u⟩) (fun x => hc _) _)).trans hb

noncomputable def bellmanReverse (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c : PhysicalTape S→ℝ) (H : ℕ) : ℕ→PhysicalTape S→ℝ
  | 0 => fun _ => 0
  | l+1 => bellmanStep μ b c (bellmanReverse μ b c H l) (H-1-l)

noncomputable def bellmanAt (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c : PhysicalTape S→ℝ) (H n : ℕ) : PhysicalTape S→ℝ :=
  bellmanReverse μ b c H (H-n)

theorem bellmanAt_last (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c : PhysicalTape S→ℝ) (H : ℕ) : bellmanAt μ b c H H=fun _ => 0 := by
  simp only [bellmanAt,Nat.sub_self,bellmanReverse]

theorem bellmanAt_succ (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c : PhysicalTape S→ℝ) (H n : ℕ) (h : n<H) :
    bellmanAt μ b c H n=bellmanStep μ b c (bellmanAt μ b c H (n+1)) n := by
  unfold bellmanAt
  have e : H-n=H-(n+1)+1 := by omega
  rw [e,bellmanReverse,show H-1-(H-(n+1))=n by omega]

theorem bellmanAt_measurable (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c : PhysicalTape S→ℝ) (H n : ℕ) (mc : Measurable c) :
    Measurable (bellmanAt μ b c H n) := by
  suffices h : ∀ l, Measurable (bellmanReverse μ b c H l) from h (H-n)
  intro l
  induction l with
  | zero => exact measurable_const
  | succ l ih => exact bellmanStep_measurable μ b c _ _ mc ih

theorem bellmanAt_bound (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ] (b : ℕ→ℝ)
    (c : PhysicalTape S→ℝ) (H n : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀ k,b k≤B) (hc : ∀ x,0≤c x) (x : PhysicalTape S) :
    0≤bellmanAt μ b c H n x ∧ bellmanAt μ b c H n x≤B := by
  suffices h : ∀ l x,0≤bellmanReverse μ b c H l x ∧ bellmanReverse μ b c H l x≤B from h (H-n) x
  intro l
  induction l with
  | zero => exact fun _ => ⟨le_rfl,hB⟩
  | succ l ih => exact bellmanStep_bound μ b c _ _ B (hb _) hc ih

#print axioms bellmanAt_succ
#print axioms bellmanAt_bound

end BellmanRecursion
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section OccupationWeights
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

abbrev PrefixWeights (S : Type*) := (j : PhysicalTerminalSlot)→TapePrefix S j.1→ℝ≥0∞

@[expose] def weightPhys (a : PrefixWeights S) (j : PhysicalTerminalSlot) (x : PhysicalTape S) : ℝ≥0∞ :=
  a j (physicalPrefix j.1 x)

omit [StandardBorelSpace S] [Nonempty S] in
theorem weightPhys_measurable (a : PrefixWeights S) (ma : ∀ j,Measurable (a j)) (j : PhysicalTerminalSlot) :
    Measurable (weightPhys a j) :=
  (ma j).comp (physicalPrefix_measurable j.1)

theorem withDensity_le_of_ae_unit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω→ℝ≥0∞) (hf : ∀ᵐ x ∂μ,f x≤1) :
    μ.withDensity f≤μ := by
  apply Measure.le_iff.2
  intro E mE
  rw [withDensity_apply _ mE]
  exact (lintegral_mono_ae (ae_restrict_of_ae hf)).trans_eq (by simp)

theorem physical_ae_transfer_to_prefix {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) {f : Ω→A} (mf : Measurable f) (w : A→ℝ≥0∞) (mw : Measurable w)
    (h : ∀ᵐ x ∂μ,w (f x)≤1) : ∀ᵐ u ∂μ.map f,w u≤1 :=
  (ae_map_iff mf.aemeasurable (measurableSet_le mw measurable_const)).2 h

/-- Arbitrary honest measurable prescribed weights yield actual prefix
occupation, not a marginal-only or weakened variable. -/
theorem occupation_of_weights (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (a : PrefixWeights S) (ma : ∀ j,Measurable (a j))
    (cap : ∀ F : Finset PhysicalTerminalSlot, ∀ᵐ x ∂μ, (∑ j∈F,weightPhys a j x)≤1) :
    ∃ q : TapeOccupation S μ,∀ j,occupationSlice μ (tapeRead S) q.val j=μ.withDensity (weightPhys a j) := by
  let P (j : PhysicalTerminalSlot) := μ.map (physicalPrefix j.1)
  have hj (j : PhysicalTerminalSlot) : ∀ᵐ x ∂μ,weightPhys a j x≤1 := by
    simpa only [Finset.sum_singleton] using cap {j}
  have ha (j : PhysicalTerminalSlot) : (P j).withDensity (a j)≤P j :=
    withDensity_le_of_ae_unit _ _ (physical_ae_transfer_to_prefix μ (physicalPrefix_measurable j.1) _ (ma j) (hj j))
  let q (j : PhysicalTerminalSlot) : DomBox (P j) := domBoxOfMeasure _ _ (ha j)
  have hq (j : PhysicalTerminalSlot) :
      occupationSlice μ (tapeRead S) q j=μ.withDensity (weightPhys a j) := by
    have e : domBoxLaw (P j) (q j)=(P j).withDensity (a j) := domBoxLaw_ofMeasure _ _ _
    unfold occupationSlice
    change observedLift μ (physicalPrefix j.1) (domBoxLaw (P j) (q j))=_
    rw [e]
    let _ := isFiniteMeasure_of_le _ (ha j)
    exact observedLift_withDensity μ (physicalPrefix_measurable j.1) _ (ma j)
  refine ⟨⟨q,fun F => ?_⟩,hq⟩
  simp_rw [hq]
  rw [finite_withDensity_sum _ _ _ (fun j _ => weightPhys_measurable a ma j)]
  exact withDensity_le_of_ae_unit _ _ (cap F)

noncomputable def remainingWeight (a : PrefixWeights S) (n : ℕ) (x : PhysicalTape S) : ℝ≥0∞ :=
  1-∑ j∈physicalDeadlineSlots n,weightPhys a j x

omit [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] in
theorem remainingWeight_le_one (a : PrefixWeights S) (n : ℕ) (x : PhysicalTape S) :
    remainingWeight a n x≤1 := tsub_le_self

omit [StandardBorelSpace S] [Nonempty S] in
theorem remainingWeight_measurable (a : PrefixWeights S) (ma : ∀ j,Measurable (a j)) (n : ℕ) :
    Measurable (remainingWeight a n) :=
  measurable_const.sub (Finset.measurable_sum _ (fun j _ => weightPhys_measurable a ma j))

omit [StandardBorelSpace S] [Nonempty S] in
theorem remainingWeight_factors (a : PrefixWeights S) (ma : ∀ j,Measurable (a j)) (n : ℕ) :
    ∃ g : TapePrefix S n→ℝ≥0∞,Measurable g ∧ (∀ u,g u≤1) ∧
      remainingWeight a (n+1)=g∘physicalPrefix n := by
  let F := physicalDeadlineSlots (n+1)
  let ah (j : PhysicalTerminalSlot) : TapePrefix S n→ℝ≥0∞ :=
    if h : j∈F then a j ∘ restrictTapePrefix (Nat.succ_le_succ_iff.1 (mem_physicalDeadlineSlots.1 h))
    else fun _ => 0
  have mah (j : PhysicalTerminalSlot) : Measurable (ah j) := by
    by_cases h : j∈F
    · dsimp only [ah]
      rw [dite_eq_left h]
      exact (ma j).comp (restrictTapePrefix_measurable _)
    · dsimp only [ah]
      rw [dite_eq_right h]
      exact measurable_const
  refine ⟨fun u => 1-∑ j∈F,ah j u,measurable_const.sub (Finset.measurable_sum _ (fun j _ => mah j)),
    fun _ => tsub_le_self,?_⟩
  funext x
  unfold remainingWeight
  change 1-∑ j∈F,weightPhys a j x=1-∑ j∈F,ah j (physicalPrefix n x)
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [ah]
  rw [dite_eq_left hj]
  exact congrArg (a j) (congrFun (physicalPrefix_factors _) x)

theorem physicalDeadlineSlots_sum_succ {M : Type*} [AddCommMonoid M]
    (f : PhysicalTerminalSlot→M) (n : ℕ) :
    (∑ j∈physicalDeadlineSlots (n+1),f j)=
      (∑ j∈physicalDeadlineSlots n,f j)+∑ u : PrefixPermutation n,f ⟨n,u⟩ := by
  simp only [physicalDeadlineSlots,Finset.sum_sigma,Finset.sum_range_succ]

omit [StandardBorelSpace S] [Nonempty S] in
theorem remainingWeight_decompose (μ : Measure (PhysicalTape S))
    (a : PrefixWeights S) (cap : ∀ F : Finset PhysicalTerminalSlot,
      ∀ᵐ x ∂μ, (∑ j∈F,weightPhys a j x)≤1) (n : ℕ) :
    ∀ᵐ x ∂μ,remainingWeight a n x=
      remainingWeight a (n+1) x+∑ u : PrefixPermutation n,weightPhys a ⟨n,u⟩ x := by
  filter_upwards [cap (physicalDeadlineSlots (n+1))] with x hx
  rw [physicalDeadlineSlots_sum_succ] at hx
  unfold remainingWeight
  rw [physicalDeadlineSlots_sum_succ]
  let s := ∑ j∈physicalDeadlineSlots n,weightPhys a j x
  let t := ∑ u : PrefixPermutation n,weightPhys a ⟨n,u⟩ x
  change 1-s=1-(s+t)+t
  have hs : s≤1 := (le_self_add).trans hx
  apply (ENNReal.add_left_inj (a := s) (hs.trans_lt ENNReal.one_lt_top).ne).1
  calc
    (1-s)+s=1 := tsub_add_cancel_of_le hs
    _=1-(s+t)+(s+t) := (tsub_add_cancel_of_le hx).symm
    _=(1-(s+t)+t)+s := by ac_rfl

noncomputable def remainingLaw (μ : Measure (PhysicalTape S)) (a : PrefixWeights S) (n : ℕ) :
    Measure (PhysicalTape S) := μ.withDensity (remainingWeight a n)

omit [StandardBorelSpace S] [Nonempty S] in
theorem remainingLaw_le (μ : Measure (PhysicalTape S)) (a : PrefixWeights S) (n : ℕ) :
    remainingLaw μ a n≤μ :=
  withDensity_le_of_ae_unit _ _ (Eventually.of_forall (remainingWeight_le_one a n))

omit [StandardBorelSpace S] [Nonempty S] in
theorem remainingLaw_zero (μ : Measure (PhysicalTape S)) (a : PrefixWeights S) :
    remainingLaw μ a 0=μ := by
  rw [remainingLaw,show remainingWeight a 0=(1 : PhysicalTape S→ℝ≥0∞) by
    funext x
    simp [remainingWeight,physicalDeadlineSlots,Finset.sum_sigma],withDensity_one]

omit [StandardBorelSpace S] [Nonempty S] in
theorem remainingLaw_add (μ : Measure (PhysicalTape S))
    (a : PrefixWeights S) (ma : ∀ j,Measurable (a j))
    (cap : ∀ F : Finset PhysicalTerminalSlot, ∀ᵐ x ∂μ, (∑ j∈F,weightPhys a j x)≤1) (n : ℕ) :
    remainingLaw μ a n=remainingLaw μ a (n+1)+
      ∑ u : PrefixPermutation n,μ.withDensity (weightPhys a ⟨n,u⟩) := by
  rw [remainingLaw,remainingLaw,finite_withDensity_sum _ _ _ (fun j _ => weightPhys_measurable a ma _),
    ← withDensity_add_right _ (Finset.measurable_sum _ (fun _ _ => weightPhys_measurable a ma _))]
  exact withDensity_congr_ae (remainingWeight_decompose μ a cap n)

#print axioms occupation_of_weights
#print axioms remainingLaw_add

end OccupationWeights
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section WeightedBellman
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

theorem conditionalPayoff_test_of_unit (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (n : ℕ) (w : TapePrefix S n→ℝ≥0∞) (mw : Measurable w)
    (hw : ∀ᵐ x ∂μ,w (physicalPrefix n x)≤1)
    (f : PhysicalTape S→ℝ) (mf : Measurable f) {B : ℝ} (hB : ∀ x,‖f x‖≤B) :
    (∫ x,f x ∂μ.withDensity (w∘physicalPrefix n))=
      ∫ x,conditionalPayoff μ (physicalPrefix n) f (physicalPrefix n x) ∂μ.withDensity (w∘physicalPrefix n) := by
  let ν := μ.map (physicalPrefix n)
  let _ : IsFiniteMeasure (ν.withDensity w) := isFiniteMeasure_of_le ν
    (withDensity_le_of_ae_unit ν w
      (physical_ae_transfer_to_prefix μ (physicalPrefix_measurable n) w mw hw))
  exact conditionalPayoff_test μ (physicalPrefix_measurable n) w mw f mf hB

noncomputable def rawBranchPayoff (b : ℕ→ℝ) (c next : PhysicalTape S→ℝ) (n : ℕ)
    (j : Option (PrefixPermutation n)) (x : PhysicalTape S) : ℝ :=
  match j with
  | none => next x
  | some u => b n-c (physicalPermuteTape ⟨n,u⟩ x)

omit [StandardBorelSpace S] [Nonempty S] in
theorem rawBranchPayoff_measurable (b : ℕ→ℝ) (c next : PhysicalTape S→ℝ) (n : ℕ)
    (j : Option (PrefixPermutation n)) (mc : Measurable c) (mn : Measurable next) :
    Measurable (rawBranchPayoff b c next n j) := by
  cases j with
  | none => exact mn
  | some u => exact measurable_const.sub (mc.comp (physicalPermuteTape_measurable ⟨n,u⟩))

omit [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] in
theorem rawBranchPayoff_bound (b : ℕ→ℝ) (c next : PhysicalTape S→ℝ) (n : ℕ)
    (j : Option (PrefixPermutation n)) {B C : ℝ} (hC : 0≤C)
    (hb : ‖b n‖≤B) (hc : ∀ x,‖c x‖≤C) (hn : ∀ x,‖next x‖≤B) (x : PhysicalTape S) :
    ‖rawBranchPayoff b c next n j x‖≤ B+C := by
  cases j with
  | none => exact (hn x).trans (le_add_of_nonneg_right hC)
  | some u => exact (norm_sub_le _ _).trans (add_le_add hb (hc _))

theorem rawBranchPayoff_read (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (b : ℕ→ℝ) (c next : PhysicalTape S→ℝ) (n : ℕ) (j : Option (PrefixPermutation n))
    (w : TapePrefix S n→ℝ≥0∞) (mw : Measurable w) (hw : ∀ᵐ x ∂μ,w (physicalPrefix n x)≤1)
    (mc : Measurable c) (mn : Measurable next)
    {B C : ℝ} (hc : ∀ x,‖c x‖≤C) (hn : ∀ x,‖next x‖≤B) :
    (∫ x,rawBranchPayoff b c next n j x ∂μ.withDensity (w∘physicalPrefix n))=
      ∫ x,branchPayoff μ b c next n j (physicalPrefix n x) ∂μ.withDensity (w∘physicalPrefix n) := by
  cases j with
  | none => exact conditionalPayoff_test_of_unit μ n w mw hw next mn hn
  | some u =>
    let r := μ.withDensity (w∘physicalPrefix n)
    let _ : IsFiniteMeasure r := isFiniteMeasure_of_le μ (withDensity_le_of_ae_unit _ _ hw)
    let d := c∘physicalPermuteTape (S := S) ⟨n,u⟩
    have md : Measurable d := mc.comp (physicalPermuteTape_measurable _)
    have h1 : Integrable d r := integrable_of_measurable_bound _ _ md (fun x => hc _)
    have h2 : Integrable (fun x => conditionalPayoff μ (physicalPrefix n) d (physicalPrefix n x)) r :=
      integrable_of_measurable_bound _ _ ((conditionalPayoff_measurable _ _ _ md).comp
        (physicalPrefix_measurable n)) (fun x => conditionalPayoff_bound _ _ _ (fun y => hc _) _)
    change (∫ x,b n-d x ∂r)=∫ x,b n-conditionalPayoff μ (physicalPrefix n) d (physicalPrefix n x) ∂r
    rw [integral_sub (integrable_const _) h1,integral_sub (integrable_const _) h2,
      conditionalPayoff_test_of_unit μ n w mw hw d md (fun x => hc _)]

noncomputable def slotLaw (μ : Measure (PhysicalTape S)) (a : PrefixWeights S) (j : PhysicalTerminalSlot) :
    Measure (PhysicalTape S) := μ.withDensity (weightPhys a j)

omit [StandardBorelSpace S] [Nonempty S] in
theorem slotLaw_le (μ : Measure (PhysicalTape S)) (a : PrefixWeights S)
    (h : ∀ F : Finset PhysicalTerminalSlot,∀ᵐ x ∂μ,(∑ j∈F,weightPhys a j x)≤1)
    (j : PhysicalTerminalSlot) : slotLaw μ a j≤μ := by
  apply withDensity_le_of_ae_unit
  simpa only [Finset.sum_singleton] using h {j}

noncomputable def weightStageReward (μ : Measure (PhysicalTape S)) (a : PrefixWeights S)
    (b : ℕ→ℝ) (c : PhysicalTape S→ℝ) (n : ℕ) : ℝ :=
  ∑ u : PrefixPermutation n,∫ x,b n-c (physicalPermuteTape ⟨n,u⟩ x) ∂slotLaw μ a ⟨n,u⟩

/-- One Bellman step consumes precisely the actual remaining mass.
The equality clause needs only observation-local support, and will
supply the deterministic first-maximizer policy. -/
theorem weightBellman_step (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (a : PrefixWeights S) (ma : ∀ j,Measurable (a j))
    (cap : ∀ F : Finset PhysicalTerminalSlot,∀ᵐ x ∂μ,(∑ j∈F,weightPhys a j x)≤1)
    (b : ℕ→ℝ) (c next : PhysicalTape S→ℝ) (n : ℕ) (B C : ℝ)
    (hC : 0≤C) (hb : ‖b n‖≤B) (hc : ∀ x,0≤c x ∧ ‖c x‖≤C)
    (hn : ∀ x,0≤next x ∧ next x≤B) (mc : Measurable c) (mn : Measurable next) :
    let V := bellmanStep μ b c next n
    let goal := weightStageReward μ a b c n + ∫ x,next x ∂remainingLaw μ a (n+1)
    goal≤(∫ x,V x ∂remainingLaw μ a n) ∧
      ((∀ u : PrefixPermutation n, ∀ᵐ x ∂slotLaw μ a ⟨n,u⟩,
          branchPayoff μ b c next n (some u) (physicalPrefix n x)=V x) →
       (∀ᵐ x ∂remainingLaw μ a (n+1),branchPayoff μ b c next n none (physicalPrefix n x)=V x) →
       goal=∫ x,V x ∂remainingLaw μ a n) := by
  let V := bellmanStep μ b c next n
  let R (j : Option (PrefixPermutation n)) : Measure (PhysicalTape S) :=
    match j with
    | none => remainingLaw μ a (n+1)
    | some u => slotLaw μ a ⟨n,u⟩
  have hR (j) : R j≤μ := by
    cases j with
    | none => exact remainingLaw_le μ a _
    | some u => exact slotLaw_le μ a cap _
  let F (j : Option (PrefixPermutation n)) (x : PhysicalTape S) :=
    branchPayoff μ b c next n j (physicalPrefix n x)
  let W (j : Option (PrefixPermutation n)) := rawBranchPayoff b c next n j
  have mV : Measurable V := bellmanStep_measurable μ b c next n mc mn
  have hV (x) : ‖V x‖≤B := by
    obtain ⟨h₀,h₁⟩ := bellmanStep_bound μ b c next n B ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hb)) (fun x => (hc x).1) hn x
    exact (Real.norm_of_nonneg h₀).trans_le h₁
  have hn' (x) : ‖next x‖≤B := (Real.norm_of_nonneg (hn x).1).trans_le (hn x).2
  have hread (j) : (∫ x,W j x ∂R j)=∫ x,F j x ∂R j := by
    cases j with
    | none =>
      obtain ⟨g,mg,hg,eq⟩ := remainingWeight_factors a ma n
      change (∫ x,W none x ∂remainingLaw μ a (n+1))=∫ x,F none x ∂remainingLaw μ a (n+1)
      rw [remainingLaw,eq]
      exact rawBranchPayoff_read μ b c next n none g mg (Eventually.of_forall (fun x => hg _)) mc mn
        (fun x => (hc x).2) hn'
    | some u =>
      have hu : ∀ᵐ x ∂μ,weightPhys a ⟨n,u⟩ x≤1 := by
        simpa only [Finset.sum_singleton] using cap {⟨n,u⟩}
      exact rawBranchPayoff_read μ b c next n (some u) (a ⟨n,u⟩) (ma _) hu mc mn
        (fun x => (hc x).2) hn'
  have hLe (j) : (∫ x,W j x ∂R j)≤∫ x,V x ∂R j := by
    rw [hread j]
    let _ : IsFiniteMeasure (R j) := isFiniteMeasure_of_le μ (hR j)
    have hF (x) : ‖F j x‖≤B+C := by
      cases j with
      | none =>
        exact (conditionalPayoff_bound μ _ _ hn' _).trans (le_add_of_nonneg_right hC)
      | some u =>
        exact (norm_sub_le _ _).trans (add_le_add hb (conditionalPayoff_bound μ _ _
          (fun x => (hc (physicalPermuteTape ⟨n,u⟩ x)).2) _))
    exact integral_mono (integrable_of_measurable_bound _ _
      ((branchPayoff_measurable μ b c next n j mc mn).comp (physicalPrefix_measurable n)) hF)
        (integrable_of_measurable_bound _ V mV hV)
        (fun x => branchPayoff_le_bellmanPrefix μ b c next n j _)
  have hEq (j) (he : ∀ᵐ x ∂R j,F j x=V x) : (∫ x,W j x ∂R j)=∫ x,V x ∂R j :=
    (hread j).trans (integral_congr_ae he)
  have hSplit : (∫ x,V x ∂remainingLaw μ a n)=
      (∫ x,V x ∂R none)+∑ u : PrefixPermutation n,∫ x,V x ∂R (some u) := by
    rw [remainingLaw_add μ a ma cap]
    let _ : IsFiniteMeasure (remainingLaw μ a (n+1)) := isFiniteMeasure_of_le μ (remainingLaw_le μ a _)
    have ht : ∑ u : PrefixPermutation n,slotLaw μ a ⟨n,u⟩≤μ := by
      calc
        _≤remainingLaw μ a (n+1)+∑ u : PrefixPermutation n,slotLaw μ a ⟨n,u⟩ := by
          intro E
          rw [Measure.add_apply]
          exact le_add_of_nonneg_left (zero_le (a := (remainingLaw μ a (n+1)) E))
        _=remainingLaw μ a n := (remainingLaw_add μ a ma cap n).symm
        _≤μ := remainingLaw_le μ a _
    let _ : IsFiniteMeasure (∑ u : PrefixPermutation n,slotLaw μ a ⟨n,u⟩) := isFiniteMeasure_of_le μ ht
    rw [show (∑ u : PrefixPermutation n,μ.withDensity (weightPhys a ⟨n,u⟩))=
        ∑ u : PrefixPermutation n,slotLaw μ a ⟨n,u⟩ from rfl,
      integral_add_measure (integrable_of_measurable_bound _ _ mV hV) (integrable_of_measurable_bound _ _ mV hV),
      integral_finsetSum_measure]
    intro u _
    let _ : IsFiniteMeasure (slotLaw μ a ⟨n,u⟩) := isFiniteMeasure_of_le μ (slotLaw_le μ a cap _)
    exact integrable_of_measurable_bound _ _ mV hV
  dsimp only
  rw [hSplit]
  constructor
  · calc
      _≤(∑ u : PrefixPermutation n,∫ x,V x ∂R (some u)) + ∫ x,V x ∂R none :=
        add_le_add (Finset.sum_le_sum (fun u _ => hLe (some u))) (hLe none)
      _=_ := add_comm _ _
  · intro hs hn
    calc
      _=(∑ u : PrefixPermutation n,∫ x,V x ∂R (some u)) + ∫ x,V x ∂R none :=
        congrArg₂ (·+·) (Finset.sum_congr rfl (fun u _ => hEq (some u) (hs u))) (hEq none hn)
      _=_ := add_comm _ _

#print axioms weightBellman_step

end WeightedBellman
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section Horizon
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- The finite stage potential proves the upper bound against every
physical weighted policy, and equality for a policy supported on
maximizers. This uses the arbitrary prefix quotas only through the true
finite source mass inequality. -/
theorem weightBellman_horizon (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (a : PrefixWeights S) (ma : ∀ j,Measurable (a j))
    (cap : ∀ F : Finset PhysicalTerminalSlot,∀ᵐ x ∂μ,(∑ j∈F,weightPhys a j x)≤1)
    (b : ℕ→ℝ) (c : PhysicalTape S→ℝ) (H : ℕ) (B C : ℝ)
    (hB : 0≤B) (hC : 0≤C) (hb : ∀ n,0≤b n ∧ b n≤B)
    (hc : ∀ x,0≤c x ∧ ‖c x‖≤C) (mc : Measurable c) :
    let V := bellmanAt μ b c H
    let payoff := ∑ n∈Finset.range H,weightStageReward μ a b c n
    payoff≤(∫ x,V 0 x ∂μ) ∧
      (((∀ n<H,∀ u : PrefixPermutation n,∀ᵐ x ∂slotLaw μ a ⟨n,u⟩,
          branchPayoff μ b c (V (n+1)) n (some u) (physicalPrefix n x)=V n x) ∧
        (∀ n<H,∀ᵐ x ∂remainingLaw μ a (n+1),
          branchPayoff μ b c (V (n+1)) n none (physicalPrefix n x)=V n x)) →
        payoff=∫ x,V 0 x ∂μ) := by
  let V := bellmanAt μ b c H
  let R (n : ℕ) := ∫ x,V n x ∂remainingLaw μ a n
  let S (n : ℕ) := ∑ k∈Finset.range n,weightStageReward μ a b c k
  have step (n : ℕ) (hn : n<H) :
      S (n+1)+R (n+1)≤S n+R n ∧
      ((∀ u : PrefixPermutation n,
          ∀ᵐ x ∂slotLaw μ a ⟨n,u⟩,branchPayoff μ b c (V (n+1)) n (some u) (physicalPrefix n x)=V n x) →
        (∀ᵐ x ∂remainingLaw μ a (n+1),branchPayoff μ b c (V (n+1)) n none (physicalPrefix n x)=V n x) →
        S (n+1)+R (n+1)=S n+R n) := by
    have e : V n=bellmanStep μ b c (V (n+1)) n := bellmanAt_succ μ b c H n hn
    have he := weightBellman_step μ a ma cap b c (V (n+1)) n B C hC
      ((Real.norm_of_nonneg (hb n).1).trans_le (hb n).2) hc
      (bellmanAt_bound μ b c H (n+1) B hB (fun k => (hb k).2) (fun x => (hc x).1))
      mc (bellmanAt_measurable μ b c H (n+1) mc)
    dsimp only at he
    rw [← e] at he
    have he2 : S (n+1)=S n+weightStageReward μ a b c n := Finset.sum_range_succ _ _
    rw [he2,add_assoc]
    exact ⟨add_le_add_right he.1 (S n),fun hs hn' => congrArg (S n+·) (he.2 hs hn')⟩
  have hle (n : ℕ) (hn : n≤H) : S n+R n≤S 0+R 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      exact (step n (lt_of_lt_of_le (Nat.lt_succ_self n) hn)).1.trans
        (ih ((Nat.le_succ n).trans hn))
  have hinder (hE : (∀ n<H,∀ u : PrefixPermutation n,∀ᵐ x ∂slotLaw μ a ⟨n,u⟩,
          branchPayoff μ b c (V (n+1)) n (some u) (physicalPrefix n x)=V n x) ∧
        (∀ n<H,∀ᵐ x ∂remainingLaw μ a (n+1),
          branchPayoff μ b c (V (n+1)) n none (physicalPrefix n x)=V n x)) (n : ℕ) (hn : n≤H) :
      S n+R n=S 0+R 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn' := lt_of_lt_of_le (Nat.lt_succ_self n) hn
      exact ((step n hn').2 (hE.1 n hn') (hE.2 n hn')).trans (ih ((Nat.le_succ n).trans hn))
  have hz : S 0=0 := by simp [S]
  have hH : R H=0 := by simp [R,V,bellmanAt_last]
  have h0 : R 0=∫ x,V 0 x ∂μ := by
    dsimp only [R]
    rw [remainingLaw_zero]
  dsimp only
  change S H≤_ ∧ _
  refine ⟨?_,fun he => ?_⟩
  · simpa only [hz,hH,h0,zero_add,add_zero] using hle H le_rfl
  · simpa only [hz,hH,h0,zero_add,add_zero] using hinder he H le_rfl

#print axioms weightBellman_horizon

end Horizon
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section FirstMaximizer
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

abbrev FiniteActionReadout (S : Type*) := (n : ℕ)→TapePrefix S n→Option (PrefixPermutation n)

noncomputable def actionOfIndex (n : ℕ) (i : ℕ) : Option (PrefixPermutation n) :=
  if h : i<Fintype.card (Option (PrefixPermutation n)) then
    (Fintype.equivFin _).symm ⟨i,h⟩ else none

theorem actionOfIndex_surj (n : ℕ) : Surjective (actionOfIndex n) := by
  intro j
  let k := Fintype.equivFin (Option (PrefixPermutation n)) j
  refine ⟨k.val,?_⟩
  rw [actionOfIndex,dite_eq_left k.isLt]
  exact (Fintype.equivFin (Option (PrefixPermutation n))).symm_apply_apply j

theorem exists_bellman_index (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) (z : TapePrefix S n) :
    ∃ i,branchPayoff μ b c next n (actionOfIndex n i) z=bellmanPrefix μ b c next n z := by
  obtain ⟨j,hj⟩ := bellmanPrefix_attained μ b c next n z
  obtain ⟨i,hi⟩ := actionOfIndex_surj n j
  exact ⟨i,hi.symm ▸ hj⟩

noncomputable def bellmanFirstIndex (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c next : PhysicalTape S→ℝ) (n : ℕ) (z : TapePrefix S n) : ℕ :=
  Nat.find (exists_bellman_index μ b c next n z)

noncomputable def greedyBellman (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c : PhysicalTape S→ℝ) (H : ℕ) : FiniteActionReadout S :=
  fun n z => actionOfIndex n (bellmanFirstIndex μ b c (bellmanAt μ b c H (n+1)) n z)

theorem greedyBellman_fiber (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c : PhysicalTape S→ℝ) (H : ℕ) (mc : Measurable c) (n : ℕ) (j : Option (PrefixPermutation n)) :
    MeasurableSet {z : TapePrefix S n | greedyBellman μ b c H n z=j} := by
  let next := bellmanAt μ b c H (n+1)
  have hn : Measurable next := bellmanAt_measurable μ b c H (n+1) mc
  have hm : Measurable (bellmanFirstIndex μ b c next n) :=
    measurable_find (exists_bellman_index μ b c next n)
      (fun k => measurableSet_eq_fun (branchPayoff_measurable μ b c next n (actionOfIndex n k) mc hn)
        (bellmanPrefix_measurable μ b c next n mc hn))
  exact hm (MeasurableSet.of_discrete (s := actionOfIndex n ⁻¹' {j}))

theorem greedyBellman_attains (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c : PhysicalTape S→ℝ) (H n : ℕ) (hn : n<H) (x : PhysicalTape S) :
    branchPayoff μ b c (bellmanAt μ b c H (n+1)) n
      (greedyBellman μ b c H n (physicalPrefix n x)) (physicalPrefix n x)=bellmanAt μ b c H n x := by
  rw [bellmanAt_succ μ b c H n hn]
  exact Nat.find_spec (exists_bellman_index μ b c _ n (physicalPrefix n x))

omit [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] in
def rawGreedyStop (g : FiniteActionReadout S) (H : ℕ) (j : PhysicalTerminalSlot)
    (z : TapePrefix S j.1) : Prop :=
  j.1<H ∧ g j.1 z=some j.2 ∧ ∀ i : Fin j.1,
    g i.val (restrictTapePrefix i.isLt.le z)=none

omit [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] in
noncomputable def greedyWeights (g : FiniteActionReadout S) (H : ℕ) : PrefixWeights S :=
  fun j z => if rawGreedyStop g H j z then 1 else 0

omit [StandardBorelSpace S] [Nonempty S] in
theorem greedyWeights_measurable (g : FiniteActionReadout S) (H : ℕ)
    (hg : ∀ n (j : Option (PrefixPermutation n)),MeasurableSet {z : TapePrefix S n | g n z=j})
    (j : PhysicalTerminalSlot) : Measurable (greedyWeights g H j) := by
  apply Measurable.ite _ measurable_const measurable_const
  have e : {z : TapePrefix S j.1 | rawGreedyStop g H j z}=
      ((if j.1<H then univ else ∅) ∩ {z | g j.1 z=some j.2}) ∩
        ⋂ i : Fin j.1, restrictTapePrefix i.isLt.le ⁻¹' {x | g i.val x=none} := by
    ext z
    by_cases h : j.1<H <;> simp only [rawGreedyStop,h,ite_true,ite_false,mem_ofPred_eq,
      mem_inter_iff,mem_iInter,mem_preimage,mem_univ,mem_empty_iff_false,true_and,false_and]
  rw [e]
  have hD : MeasurableSet (if j.1<H then (univ : Set (TapePrefix S j.1)) else ∅) := by
    split <;> simp
  exact (hD.inter (hg _ _)).inter
    (MeasurableSet.iInter (fun i => restrictTapePrefix_measurable i.isLt.le (hg _ _)))

omit [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] in
theorem greedy_on_tape (g : FiniteActionReadout S) (H : ℕ) (j : PhysicalTerminalSlot) (x : PhysicalTape S) :
    weightPhys (greedyWeights g H) j x =
      if j.1<H ∧ g j.1 (physicalPrefix j.1 x)=some j.2 ∧ ∀ i<j.1,g i (physicalPrefix i x)=none
      then 1 else 0 := by
  unfold weightPhys greedyWeights rawGreedyStop
  congr 1
  apply propext
  constructor
  · rintro ⟨h₁,h₂,hh⟩
    refine ⟨h₁,h₂,fun i hi => ?_⟩
    rw [physicalPrefix_factors (m := j.1) hi.le]
    exact hh ⟨i,hi⟩
  · rintro ⟨h₁,h₂,hh⟩
    refine ⟨h₁,h₂,fun i => ?_⟩
    rw [← show physicalPrefix i.val x=restrictTapePrefix i.isLt.le (physicalPrefix j.1 x)
        from congrFun (physicalPrefix_factors i.isLt.le) x]
    exact hh i.val i.isLt

omit [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] in
theorem greedy_unique_positive (g : FiniteActionReadout S) (H : ℕ) (x : PhysicalTape S)
    {i j : PhysicalTerminalSlot}
    (hi : weightPhys (greedyWeights g H) i x≠0) (hj : weightPhys (greedyWeights g H) j x≠0) :
    i=j := by
  rw [greedy_on_tape] at hi hj
  let h (k : PhysicalTerminalSlot) := k.1<H ∧
    g k.1 (physicalPrefix k.1 x)=some k.2 ∧ ∀ l<k.1,g l (physicalPrefix l x)=none
  have hi' : h i := by by_contra hc; exact hi (ite_eq_right hc)
  have hj' : h j := by by_contra hc; exact hj (ite_eq_right hc)
  have e : i.1=j.1 := by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact False.elim (Option.some_ne_none _ (hi'.2.1.symm.trans (hj'.2.2 _ h)))
    · exact h
    · exact False.elim (Option.some_ne_none _ (hj'.2.1.symm.trans (hi'.2.2 _ h)))
  rcases i with ⟨n,u⟩
  rcases j with ⟨m,v⟩
  change n=m at e
  subst m
  exact congrArg (Sigma.mk n) (Option.some.inj (hi'.2.1.symm.trans hj'.2.1))

omit [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] in
theorem greedyWeights_cap (g : FiniteActionReadout S) (H : ℕ)
    (F : Finset PhysicalTerminalSlot) (x : PhysicalTape S) :
    (∑ j∈F,weightPhys (greedyWeights g H) j x)≤1 := by
  by_cases h : ∃ j∈F,weightPhys (greedyWeights g H) j x≠0
  · obtain ⟨j,hj,hz⟩ := h
    rw [Finset.sum_eq_single j (fun k _ hkj => not_not.mp (fun hk =>
      hkj (greedy_unique_positive g H x hk hz))) (fun hc => False.elim (hc hj)),greedy_on_tape]
    split <;> simp
  · rw [Finset.sum_eq_zero (fun j hj => not_not.mp (fun hh => h ⟨j,hj,hh⟩))]
    exact zero_le

omit [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] in
theorem greedy_continue_of_remaining (g : FiniteActionReadout S) (H n : ℕ) (hn : n<H)
    (x : PhysicalTape S) (hx : remainingWeight (greedyWeights g H) (n+1) x≠0) :
    g n (physicalPrefix n x)=none := by
  by_contra h
  let p (k : ℕ) := k≤n ∧ g k (physicalPrefix k x)≠none
  have he : ∃ k,p k := ⟨n,le_rfl,h⟩
  let k := Nat.find he
  have hk : p k := Nat.find_spec he
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.1 hk.2
  have old (l : ℕ) (hl : l<k) : g l (physicalPrefix l x)=none := by
    by_contra h'
    exact (Nat.find_min he hl) ⟨hl.le.trans hk.1,h'⟩
  have hm : weightPhys (greedyWeights g H) ⟨k,u⟩ x=1 := by
    rw [greedy_on_tape,ite_eq_left ⟨hk.1.trans_lt hn,hu,old⟩]
  have hs : 1≤∑ j∈physicalDeadlineSlots (n+1),weightPhys (greedyWeights g H) j x := by
    rw [← hm]
    exact Finset.single_le_sum (f := fun j => weightPhys (greedyWeights g H) j x)
      (fun _ _ => zero_le) (mem_physicalDeadlineSlots.2 (Nat.succ_le_succ hk.1))
  exact hx (tsub_eq_zero_iff_le.2 hs)

theorem greedy_weights_exact_horizon (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (b : ℕ→ℝ) (c : PhysicalTape S→ℝ) (H : ℕ) (B C : ℝ)
    (hB : 0≤B) (hC : 0≤C) (hb : ∀ n,0≤b n∧b n≤B) (hc : ∀ x,0≤c x∧‖c x‖≤C) (mc : Measurable c) :
    let a := greedyWeights (greedyBellman μ b c H) H
    (∑ n∈Finset.range H,weightStageReward μ a b c n)=∫ x,bellmanAt μ b c H 0 x ∂μ := by
  let g := greedyBellman μ b c H
  let a := greedyWeights g H
  have ma (j) : Measurable (a j) := greedyWeights_measurable g H (greedyBellman_fiber μ b c H mc) j
  apply (weightBellman_horizon μ a ma (fun F => Eventually.of_forall (greedyWeights_cap g H F))
    b c H B C hB hC hb hc mc).2
  constructor
  · intro n hn u
    change ∀ᵐ x ∂μ.withDensity (weightPhys a ⟨n,u⟩),
      branchPayoff μ b c (bellmanAt μ b c H (n+1)) n (some u) (physicalPrefix n x)=
        bellmanAt μ b c H n x
    apply (ae_withDensity_iff (weightPhys_measurable a ma _)).2
    refine Eventually.of_forall (fun x hx => ?_)
    have h : g n (physicalPrefix n x)=some u := by
      by_contra h'
      exact hx ((greedy_on_tape g H ⟨n,u⟩ x).trans (ite_eq_right (fun hh => h' hh.2.1)))
    rw [← h]
    exact greedyBellman_attains μ b c H n hn x
  · intro n hn
    change ∀ᵐ x ∂μ.withDensity (remainingWeight a (n+1)),
      branchPayoff μ b c (bellmanAt μ b c H (n+1)) n none (physicalPrefix n x)=
        bellmanAt μ b c H n x
    apply (ae_withDensity_iff (remainingWeight_measurable a ma _)).2
    refine Eventually.of_forall (fun x hx => ?_)
    rw [← greedy_continue_of_remaining g H n hn x hx]
    exact greedyBellman_attains μ b c H n hn x

#print axioms greedy_weights_exact_horizon

end FirstMaximizer
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section PriceLedger
variable {S : Type*} [MeasurableSpace S]

/-- One finite subfamily of the disjoint union of deadline and algebra
indices; omitting an index sets its rational price to zero. -/
structure TapePrices (A : TapeGeneratingAlgebra (PhysicalTape S)) where
  indices : Finset (TapeQuota A)
  price : indices→ℚ
  nonneg : ∀ i,0≤price i

variable {A : TapeGeneratingAlgebra (PhysicalTape S)}

def TapePrices.total (P : TapePrices A) : ℝ := ∑ i : P.indices,(P.price i : ℝ)

theorem TapePrices.price_nonneg (P : TapePrices A) (i : P.indices) : 0≤(P.price i:ℝ) := by
  exact_mod_cast P.nonneg i

theorem TapePrices.total_nonneg (P : TapePrices A) : 0≤P.total :=
  Finset.sum_nonneg (fun i _ => P.price_nonneg i)

noncomputable def TapePrices.eventCost (P : TapePrices A) (i : P.indices) (x : PhysicalTape S) : ℝ :=
  match i.val with
  | .inl _ => 0
  | .inr E => Set.indicator E.val (fun _ => (P.price i : ℝ)) x

noncomputable def TapePrices.cost (P : TapePrices A) (x : PhysicalTape S) : ℝ :=
  ∑ i : P.indices, P.eventCost i x

noncomputable def TapePrices.deadlineWeight (P : TapePrices A) (N : ℕ→ℕ) (i : P.indices)
    (n : ℕ) : ℝ :=
  match i.val with
  | .inl k => if n+1≤N k then (P.price i:ℝ) else 0
  | .inr _ => 0

noncomputable def TapePrices.bonus (P : TapePrices A) (N : ℕ→ℕ) (n : ℕ) : ℝ :=
  ∑ i : P.indices,P.deadlineWeight N i n

noncomputable def TapePrices.cutoff (P : TapePrices A) (N : ℕ→ℕ) (i : P.indices) : ℕ :=
  match i.val with
  | .inl k => if 0<P.price i then N k else 0
  | .inr _ => 0

noncomputable def TapePrices.horizon (P : TapePrices A) (N : ℕ→ℕ) : ℕ :=
  Finset.univ.sup (P.cutoff N)

theorem TapePrices.cutoff_le (P : TapePrices A) (N : ℕ→ℕ) (i : P.indices) :
    P.cutoff N i≤P.horizon N := Finset.le_sup (Finset.mem_univ i)

theorem TapePrices.cost_measurable (P : TapePrices A) : Measurable P.cost := by
  apply Finset.measurable_sum
  intro i _
  unfold TapePrices.eventCost
  split
  · exact measurable_const
  · exact measurable_const.indicator (A.measurable _ (Subtype.property _))

theorem TapePrices.cost_bounds (P : TapePrices A) (x : PhysicalTape S) :
    0≤P.cost x ∧ ‖P.cost x‖≤P.total := by
  have h (i : P.indices) : 0≤P.eventCost i x ∧ P.eventCost i x≤(P.price i:ℝ) := by
    unfold TapePrices.eventCost
    split
    · exact ⟨le_rfl,P.price_nonneg i⟩
    · rename_i E e
      by_cases he : x∈E.val
      · rw [Set.indicator_of_mem he]
        exact ⟨P.price_nonneg i,le_rfl⟩
      · rw [Set.indicator_of_notMem he]
        exact ⟨le_rfl,P.price_nonneg i⟩
  have h₀ : 0≤P.cost x := Finset.sum_nonneg (fun i _ => (h i).1)
  exact ⟨h₀,(Real.norm_of_nonneg h₀).trans_le (Finset.sum_le_sum (fun i _ => (h i).2))⟩

theorem TapePrices.bonus_bounds (P : TapePrices A) (N : ℕ→ℕ) (n : ℕ) :
    0≤P.bonus N n∧P.bonus N n≤P.total := by
  have h (i : P.indices) : 0≤P.deadlineWeight N i n ∧ P.deadlineWeight N i n≤(P.price i:ℝ) := by
    unfold TapePrices.deadlineWeight
    split
    · split
      · exact ⟨P.price_nonneg i,le_rfl⟩
      · exact ⟨le_rfl,P.price_nonneg i⟩
    · exact ⟨le_rfl,P.price_nonneg i⟩
  exact ⟨Finset.sum_nonneg (fun i _ => (h i).1),Finset.sum_le_sum (fun i _ => (h i).2)⟩

theorem TapePrices.integral_cost (P : TapePrices A) (ν : Measure (PhysicalTape S)) [IsFiniteMeasure ν] :
    (∫ x,P.cost x ∂ν)=∑ i : P.indices,
      match i.val with
      | .inl _ => (0:ℝ)
      | .inr E => (P.price i:ℝ)*(ν E.val).toReal := by
  unfold TapePrices.cost
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    cases hi : i.val with
    | inl k =>
      simp only [TapePrices.eventCost,hi,integral_zero]
    | inr E =>
      unfold TapePrices.eventCost
      rw [hi,integral_indicator (A.measurable E.val E.property),integral_const,Measure.real,
        Measure.restrict_apply_univ,smul_eq_mul,mul_comm]
  · intro i _
    unfold TapePrices.eventCost
    split
    · exact integrable_const _
    · rename_i E e
      exact (integrable_const _).indicator (A.measurable E.val E.property)

noncomputable def TapePrices.deadlineTargetPayment (P : TapePrices A) : ℝ :=
  ∑ i : P.indices,match i.val with
    | .inl k => (P.price i:ℝ)*deadlineTarget k
    | .inr _ => 0

noncomputable def TapePrices.constantPayment (P : TapePrices A) : ℝ :=
  ∑ i : P.indices,match i.val with
    | .inl _ => 0
    | .inr _ => (P.price i:ℝ)

theorem TapePrices.target_payoff (P : TapePrices A) (ν : Measure (PhysicalTape S)) [IsFiniteMeasure ν] :
    (∑ i : P.indices,(P.price i:ℝ)*tapeQuotaTarget ν A i.val)=
       P.deadlineTargetPayment-(∫ x,P.cost x ∂ν)+P.constantPayment := by
  rw [P.integral_cost ν,TapePrices.deadlineTargetPayment,TapePrices.constantPayment,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : i.val <;> simp only [tapeQuotaTarget] <;> ring

variable [StandardBorelSpace S] [Nonempty S]

noncomputable def TapePrices.deadlinePolicyPayment (P : TapePrices A) (μ : Measure (PhysicalTape S))
    [IsFiniteMeasure μ] (N : ℕ→ℕ) (q : TapeOccupation S μ) : ℝ :=
  ∑ i : P.indices,match i.val with
    | .inl k => (P.price i:ℝ)*deadlineScore μ (N k) q
    | .inr _ => 0

theorem TapePrices.policy_payoff (P : TapePrices A) (μ : Measure (PhysicalTape S))
    [IsProbabilityMeasure μ] (N : ℕ→ℕ) (q : TapeOccupation S μ) :
    (∑ i : P.indices,(P.price i:ℝ)*tapeQuotaScore μ A N i.val q)=
       P.deadlinePolicyPayment μ N q-
         (∫ x,P.cost x ∂occupationOutput μ (tapeRead S) (tapeMoves S) q.val)+P.constantPayment := by
  let ν := occupationOutput μ (tapeRead S) (tapeMoves S) q.val
  let _ : IsFiniteMeasure ν := ⟨(finiteOutput_le_one μ q univ).trans_lt ENNReal.one_lt_top⟩
  change _=P.deadlinePolicyPayment μ N q-(∫ x,P.cost x ∂ν)+P.constantPayment
  rw [P.integral_cost ν,TapePrices.deadlinePolicyPayment,TapePrices.constantPayment,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : i.val <;> simp only [tapeQuotaScore,outputScore,ν] <;> ring

#print axioms TapePrices.target_payoff
#print axioms TapePrices.policy_payoff

end PriceLedger
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section PriceAccounting
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  {A : TapeGeneratingAlgebra (PhysicalTape S)}

theorem TapePrices.deadline_reorder (P : TapePrices A) (N : ℕ→ℕ)
    (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ] (q : TapeOccupation S μ)
    (a : PrefixWeights S) (hq : ∀ j,occupationSlice μ (tapeRead S) q.val j=slotLaw μ a j)
    (cap : ∀ F : Finset PhysicalTerminalSlot,∀ᵐ x ∂μ,(∑ j∈F,weightPhys a j x)≤1) :
    P.deadlinePolicyPayment μ N q=
      ∑ j∈physicalDeadlineSlots (P.horizon N),P.bonus N j.1*(slotLaw μ a j univ).toReal := by
  unfold TapePrices.deadlinePolicyPayment TapePrices.bonus
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : i.val with
  | inr E =>
    simp only [TapePrices.deadlineWeight,hi,zero_mul,Finset.sum_const_zero]
  | inl k =>
    simp only [TapePrices.deadlineWeight,hi,deadlineScore,occupationDeadline,hq]
    by_cases hw : 0<P.price i
    · have hH : N k≤P.horizon N := by
        simpa only [TapePrices.cutoff,hi,ite_eq_left hw] using P.cutoff_le N i
      let M (j : PhysicalTerminalSlot) := (slotLaw μ a j univ).toReal
      rw [ENNReal.toReal_sum (fun j _ => ((slotLaw_le μ a cap j) univ |>.trans_lt
        (by rw [measure_univ]; exact ENNReal.one_lt_top)).ne),Finset.mul_sum]
      calc
        _=∑ j∈physicalDeadlineSlots (N k),(if j.1+1≤N k then (P.price i:ℝ) else 0)*M j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [ite_eq_left (mem_physicalDeadlineSlots.1 hj)]
        _=∑ j∈physicalDeadlineSlots (P.horizon N),(if j.1+1≤N k then (P.price i:ℝ) else 0)*M j :=
          Finset.sum_subset (physicalDeadlineSlots_monotone hH)
            (fun j _ h => by rw [ite_eq_right (fun e => h (mem_physicalDeadlineSlots.2 e)),zero_mul])
    · have hz : P.price i=0 := (le_of_not_gt hw).antisymm (P.nonneg i)
      simp only [hz,Rat.cast_zero,ite_self,zero_mul,Finset.sum_const_zero]

noncomputable def weightTruncatedOutput (μ : Measure (PhysicalTape S)) (a : PrefixWeights S) (H : ℕ) :
    Measure (PhysicalTape S) :=
  ∑ j∈physicalDeadlineSlots H,(slotLaw μ a j).map (physicalPermuteTape j)

theorem weightTruncatedOutput_le (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (q : TapeOccupation S μ) (a : PrefixWeights S)
    (hq : ∀ j,occupationSlice μ (tapeRead S) q.val j=slotLaw μ a j) (H : ℕ) :
    weightTruncatedOutput μ a H≤occupationOutput μ (tapeRead S) (tapeMoves S) q.val := by
  apply Measure.le_iff.2
  intro E mE
  rw [weightTruncatedOutput,Measure.finsetSum_apply,occupationOutput,Measure.sum_apply _ mE,ENNReal.tsum_eq_iSup_sum]
  simp_rw [hq]
  exact le_iSup (fun G : Finset PhysicalTerminalSlot => ∑ j∈G,(Measure.map (tapeMoves S j) (slotLaw μ a j)) E) _

theorem weightTruncatedOutput_eq (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (q : TapeOccupation S μ) (a : PrefixWeights S)
    (hq : ∀ j,occupationSlice μ (tapeRead S) q.val j=slotLaw μ a j)
    (H : ℕ) (hz : ∀ j,H≤j.1 → ∀ z,a j z=0) :
    weightTruncatedOutput μ a H=occupationOutput μ (tapeRead S) (tapeMoves S) q.val := by
  ext E mE
  rw [weightTruncatedOutput,Measure.finsetSum_apply,occupationOutput,Measure.sum_apply _ mE]
  simp_rw [hq]
  symm
  apply tsum_eq_sum
  intro j hj
  have h : H≤j.1 := by
    have hh : ¬ j.1+1≤H := fun hx => hj (mem_physicalDeadlineSlots.2 hx)
    omega
  have e : weightPhys a j=0 := funext (fun x => hz j h (physicalPrefix j.1 x))
  rw [slotLaw,e,withDensity_zero,Measure.map_zero]
  rw [Measure.coe_zero,Pi.zero_apply]

theorem TapePrices.weight_reward_identity (P : TapePrices A) (N : ℕ→ℕ)
    (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ] (q : TapeOccupation S μ)
    (a : PrefixWeights S) (hq : ∀ j,occupationSlice μ (tapeRead S) q.val j=slotLaw μ a j)
    (cap : ∀ F : Finset PhysicalTerminalSlot,∀ᵐ x ∂μ,(∑ j∈F,weightPhys a j x)≤1) :
    (∑ n∈Finset.range (P.horizon N),weightStageReward μ a (P.bonus N) P.cost n)=
      P.deadlinePolicyPayment μ N q-∫ x,P.cost x ∂weightTruncatedOutput μ a (P.horizon N) := by
  let m (j : PhysicalTerminalSlot) := slotLaw μ a j
  have hfin (j) : IsFiniteMeasure (m j) := isFiniteMeasure_of_le μ (slotLaw_le μ a cap j)
  have iC (j) : Integrable (P.cost∘physicalPermuteTape j) (m j) := by
    let _ := hfin j
    exact integrable_of_measurable_bound _ _ (P.cost_measurable.comp (physicalPermuteTape_measurable j))
      (fun x => (P.cost_bounds _).2)
  have iC' (j) : Integrable P.cost ((m j).map (physicalPermuteTape j)) :=
    (integrable_map_measure P.cost_measurable.aestronglyMeasurable
      (physicalPermuteTape_measurable j).aemeasurable).2 (iC j)
  rw [P.deadline_reorder N μ q a hq cap,weightTruncatedOutput,
    integral_finsetSum_measure (fun j _ => iC' j),← Finset.sum_sub_distrib]
  simp only [physicalDeadlineSlots,Finset.sum_sigma,weightStageReward]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro u _
  let j : PhysicalTerminalSlot := ⟨n,u⟩
  change (∫ x,P.bonus N n-P.cost (physicalPermuteTape j x) ∂m j)=
    P.bonus N j.1*(m j univ).toReal-∫ x,P.cost x ∂(m j).map (physicalPermuteTape j)
  let _ := hfin j
  change (∫ x,P.bonus N n-(P.cost∘physicalPermuteTape j) x ∂m j)=_
  rw [integral_sub (integrable_const _) (iC j),integral_const,Measure.real,smul_eq_mul,
    integral_map (physicalPermuteTape_measurable j).aemeasurable P.cost_measurable.aestronglyMeasurable,
    mul_comm ((m j univ).toReal) (P.bonus N n)]
  rfl

noncomputable def TapePrices.value (P : TapePrices A) (N : ℕ→ℕ)
    (μ : Measure (PhysicalTape S)) : ℝ :=
  ∫ x,bellmanAt μ (P.bonus N) P.cost (P.horizon N) 0 x ∂μ

/-- The literal printed V is the maximum priced support value, not merely
an upper certificate; both operators use the same actual fixed-prior
conditional laws, payoff and physical output. -/
theorem TapePrices.value_is_max (P : TapePrices A) (N : ℕ→ℕ)
    (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ] :
    let pay (q : TapeOccupation S μ) := P.deadlinePolicyPayment μ N q-
      ∫ x,P.cost x ∂occupationOutput μ (tapeRead S) (tapeMoves S) q.val
    (∀ q,pay q≤P.value N μ)∧∃ q,pay q=P.value N μ := by
  dsimp only
  constructor
  · intro q
    let a (j : PhysicalTerminalSlot) := occupationPrefixDensity μ (tapeRead S) q.val j
    have ma (j) : Measurable (a j) := occupationPrefixDensity_measurable μ (tapeRead S) q.val j
    have hq (j : PhysicalTerminalSlot) :
      occupationSlice μ (tapeRead S) q.val j=slotLaw μ a j :=
        occupationSlice_eq_density μ (tapeRead S) (fun j => physicalPrefix_measurable j.1) q.val j
    have cap (F : Finset PhysicalTerminalSlot) : ∀ᵐ x ∂μ,(∑ j∈F,weightPhys a j x)≤1 :=
      occupationPrefixDensity_sum_ae_le_one μ (tapeRead S) (fun j => physicalPrefix_measurable j.1) q F
    let ν := occupationOutput μ (tapeRead S) (tapeMoves S) q.val
    let _ : IsFiniteMeasure ν := ⟨(finiteOutput_le_one μ q univ).trans_lt ENNReal.one_lt_top⟩
    have he : (∫ x,P.cost x ∂weightTruncatedOutput μ a (P.horizon N))≤∫ x,P.cost x ∂ν :=
      integral_mono_measure (weightTruncatedOutput_le μ q a hq _)
        (Eventually.of_forall (fun x => (P.cost_bounds x).1))
        (integrable_of_measurable_bound _ _ P.cost_measurable (fun x => (P.cost_bounds x).2))
    have hcore := (weightBellman_horizon μ a ma cap (P.bonus N) P.cost (P.horizon N)
      P.total P.total P.total_nonneg P.total_nonneg (P.bonus_bounds N) P.cost_bounds P.cost_measurable).1
    rw [P.weight_reward_identity N μ q a hq cap] at hcore
    exact (sub_le_sub_left he _).trans hcore
  · let g := greedyBellman μ (P.bonus N) P.cost (P.horizon N)
    let a := greedyWeights g (P.horizon N)
    have ma (j) : Measurable (a j) :=
      greedyWeights_measurable g _ (greedyBellman_fiber μ _ P.cost _ P.cost_measurable) j
    have cap (F : Finset PhysicalTerminalSlot) : ∀ᵐ x ∂μ,(∑ j∈F,weightPhys a j x)≤1 :=
      Eventually.of_forall (greedyWeights_cap g _ F)
    obtain ⟨q,hq⟩ := occupation_of_weights μ a ma cap
    have hz (j : PhysicalTerminalSlot) (hj : P.horizon N≤j.1) (z : TapePrefix S j.1) : a j z=0 := by
      exact ite_eq_right (fun h : rawGreedyStop g _ j z => (not_lt_of_ge hj) h.1)
    refine ⟨q,?_⟩
    have hcore := greedy_weights_exact_horizon μ (P.bonus N) P.cost (P.horizon N) P.total P.total
      P.total_nonneg P.total_nonneg (P.bonus_bounds N) P.cost_bounds P.cost_measurable
    change (∑ n∈Finset.range (P.horizon N),weightStageReward μ a (P.bonus N) P.cost n)=P.value N μ at hcore
    rw [P.weight_reward_identity N μ q a hq cap,weightTruncatedOutput_eq μ q a hq _ hz] at hcore
    exact hcore

#print axioms TapePrices.value_is_max

end PriceAccounting
end InvariantsUniversality.Transport.FiniteReads

namespace InvariantsUniversality.Transport.FiniteReads
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped MeasureTheory ENNReal ProbabilityTheory Topology BigOperators Classical

section ClosedBookStatement
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  {A : TapeGeneratingAlgebra (PhysicalTape S)}

/-- The actual conditionals used in the recursion integrate correctly on
every event of the relevant coordinate-prefix σ-field. -/
theorem conditionalPayoff_prefix_event (μ : Measure (PhysicalTape S)) [IsFiniteMeasure μ]
    (n : ℕ) (E : Set (TapePrefix S n)) (mE : MeasurableSet E)
    (f : PhysicalTape S→ℝ) (mf : Measurable f) {B : ℝ} (hB : ∀ x,‖f x‖≤B) :
    (∫ x in physicalPrefix n ⁻¹' E,f x ∂μ)=
      ∫ x in physicalPrefix n ⁻¹' E,conditionalPayoff μ (physicalPrefix n) f (physicalPrefix n x) ∂μ := by
  let w : TapePrefix S n→ℝ≥0∞ := E.indicator 1
  have mw : Measurable w := measurable_const.indicator mE
  have hw : ∀ᵐ x ∂μ,w (physicalPrefix n x)≤1 := Eventually.of_forall (fun x => by
    by_cases hx : physicalPrefix n x∈E <;> simp [w,hx])
  have eq : w∘physicalPrefix n=(physicalPrefix n ⁻¹' E).indicator 1 := by
    funext x
    by_cases hx : physicalPrefix n x∈E <;> simp [w,hx]
  have e := conditionalPayoff_test_of_unit μ n w mw hw f mf hB
  rw [eq,withDensity_indicator_one (physicalPrefix_measurable n mE)] at e
  exact e

/-- Exact form of the displayed backwards recursion, with the
minimum taken over the actual permutations of the length-(n+1)
physical prefix (not over an abstract set of rewards). -/
theorem bellmanAt_printed_step (μ : Measure (PhysicalTape S)) (b : ℕ→ℝ)
    (c : PhysicalTape S→ℝ) (H n : ℕ) (hn : n<H) (x : PhysicalTape S) :
    bellmanAt μ b c H n x=max
      (conditionalPayoff μ (physicalPrefix n) (bellmanAt μ b c H (n+1)) (physicalPrefix n x))
      (b n-Finset.univ.inf' Finset.univ_nonempty (fun u : PrefixPermutation n =>
        conditionalPayoff μ (physicalPrefix n) (c∘physicalPermuteTape ⟨n,u⟩) (physicalPrefix n x))) := by
  let next := bellmanAt μ b c H (n+1)
  let z := physicalPrefix n x
  let C (u : PrefixPermutation n) := conditionalPayoff μ (physicalPrefix n)
    (c∘physicalPermuteTape ⟨n,u⟩) z
  let m := Finset.univ.inf' Finset.univ_nonempty C
  let W := conditionalPayoff μ (physicalPrefix n) next z
  rw [bellmanAt_succ μ b c H n hn]
  change bellmanPrefix μ b c next n z=max W (b n-m)
  apply le_antisymm
  · obtain ⟨j,hj⟩ := bellmanPrefix_attained μ b c next n z
    rw [← hj]
    cases j with
    | none => exact le_max_left _ _
    | some u =>
      have heu : m≤C u := Finset.inf'_le C (Finset.mem_univ u)
      exact (sub_le_sub_left heu (b n)).trans (le_max_right _ _)
  · apply max_le
    · exact branchPayoff_le_bellmanPrefix μ b c next n none z
    · obtain ⟨u,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty C
      change m=C u at he
      rw [he]
      exact branchPayoff_le_bellmanPrefix μ b c next n (some u) z

theorem TapePrices.value_zero_horizon (P : TapePrices A) (N : ℕ→ℕ)
    (μ : Measure (PhysicalTape S)) (h : P.horizon N=0) :
    P.value N μ=0 := by
  unfold TapePrices.value
  rw [h,bellmanAt_last,integral_zero]

theorem scheduled_price_is_printed_test (μ ν : Measure (PhysicalTape S))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : TapeGeneratingAlgebra (PhysicalTape S)) (N : ℕ→ℕ) :
    ScheduledPriceFeasible μ ν A N ↔
      ∀ P : TapePrices A,P.deadlineTargetPayment-(∫ x,P.cost x ∂ν)≤P.value N μ := by
  constructor
  · intro h P
    obtain ⟨q,hq⟩ := h P.indices P.price P.nonneg
    rw [P.target_payoff ν,P.policy_payoff μ N q] at hq
    exact (le_of_add_le_add_right hq).trans ((P.value_is_max N μ).1 q)
  · intro h F w hw
    let P : TapePrices A := ⟨F,w,hw⟩
    obtain ⟨q,hq⟩ := (P.value_is_max N μ).2
    refine ⟨q,?_⟩
    change (∑ i : P.indices,(P.price i:ℝ)*tapeQuotaTarget ν A i.val)≤
      ∑ i : P.indices,(P.price i:ℝ)*tapeQuotaScore μ A N i.val q
    rw [P.target_payoff ν,P.policy_payoff μ N q]
    dsimp only at hq
    rw [hq]
    exact add_le_add_left (h P) _

end ClosedBookStatement

section PrintedFiniteReads
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {A : TapeGeneratingAlgebra (PhysicalTape S)}

omit [StandardBorelSpace S] in
/-- The book assumes no Nonempty instance for the alphabet.
A probability law on full tapes already supplies it. -/
theorem alphabet_nonempty_of_probability (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ] :
    Nonempty S := by
  by_contra h
  have hu : (univ : Set (PhysicalTape S))=∅ := by
    ext x
    exact False.elim (h ⟨x 0⟩)
  have e : (1:ℝ≥0∞)=0 := by
    rw [← measure_univ (μ := μ),hu,measure_empty]
  exact one_ne_zero e

noncomputable def TapePrices.printedValue (P : TapePrices A) (N : ℕ→ℕ)
    (μ : Measure (PhysicalTape S)) [IsProbabilityMeasure μ] : ℝ :=
  let _ : Nonempty S := alphabet_nonempty_of_probability μ
  P.value N μ

def PassingDeadlineSchedule (μ ν : Measure (PhysicalTape S)) [IsProbabilityMeasure μ]
    (A : TapeGeneratingAlgebra (PhysicalTape S)) (N : ℕ→ℕ) : Prop :=
  (∀ k,0<N k) ∧ StrictMono N ∧
  ∀ P : TapePrices A,P.deadlineTargetPayment-(∫ x,P.cost x ∂ν)≤P.printedValue N μ

/-- Exact finite-read reassortment: both directions, and one actual
single randomized Borel policy for every passing schedule. Index k=0
is the printed k=1; physical time n=0 means a one-coordinate prefix.
The stopping law is under the actual input independent of the seed,
and its pushed output is the prescribed measure on all Borel events. -/
theorem printed_finite_read_reassortment
    (μ ν : Measure (PhysicalTape S)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : TapeGeneratingAlgebra (PhysicalTape S)) :
    ((∃ R : PhysicalReadRule S, physicalRuleOutput μ R=ν ∧ physicalRuleStopProbability μ R=1) ↔
      ∃ N : ℕ→ℕ,PassingDeadlineSchedule μ ν A N) ∧
    ∀ N : ℕ→ℕ,PassingDeadlineSchedule μ ν A N →
      ∃ R : PhysicalReadRule S,physicalRuleOutput μ R=ν ∧ physicalRuleStopProbability μ R=1 ∧
        ∀ k,ENNReal.ofReal (deadlineTarget k)≤physicalRuleDeadline μ R (N k) := by
  let _ : Nonempty S := alphabet_nonempty_of_probability μ
  have HS (N : ℕ→ℕ) :
      (∀ P : TapePrices A,P.deadlineTargetPayment-(∫ x,P.cost x ∂ν)≤P.printedValue N μ) ↔
      ∃ R : PhysicalReadRule S,physicalRuleOutput μ R=ν ∧ physicalRuleStopProbability μ R=1 ∧
        ∀ k,ENNReal.ofReal (deadlineTarget k)≤physicalRuleDeadline μ R (N k) :=
    (scheduled_price_is_printed_test μ ν A N).symm.trans (scheduled_price_feasible_iff_rule μ ν A N)
  have each (N : ℕ→ℕ) (h : PassingDeadlineSchedule μ ν A N) := (HS N).1 h.2.2
  refine ⟨⟨?_,?_⟩,each⟩
  · rintro ⟨R,hO,hT⟩
    obtain ⟨N,hpos,hmono,hdead⟩ := physicalRule_has_schedule μ R hT
    exact ⟨N,hpos,hmono,(HS N).2 ⟨R,hO,hT,hdead⟩⟩
  · rintro ⟨N,hN⟩
    obtain ⟨R,hO,hT,_⟩ := each N hN
    exact ⟨R,hO,hT⟩

#print axioms conditionalPayoff_prefix_event
#print axioms bellmanAt_printed_step
#print axioms TapePrices.value_zero_horizon
#print axioms printed_finite_read_reassortment

end PrintedFiniteReads
end InvariantsUniversality.Transport.FiniteReads
