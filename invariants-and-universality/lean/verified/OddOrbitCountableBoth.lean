module
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import SharpRepairFrontierMaps
public import SharpRepairBorelExactBandCover
import all SharpRepairFrontierMaps

public section
set_option linter.unusedSectionVars false
open Function Set MeasureTheory
open scoped Classical ENNReal
namespace InvariantsUniversality.Transport.OddCorrection
variable {Ω I P : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace P]

/-- Rewire the given physical chart while fixing the existing map outside
its image. The lookup is the measurable inverse on the actual image. -/
noncomputable def rewireChart (e : I × P → Ω) (he : MeasurableEmbedding e)
    (σ : I → I) (m : Ω → Ω) (z : Ω) : Ω :=
  if h : z ∈ range e then
    let a := he.equivRange.symm ⟨z,h⟩
    e (σ a.1,a.2)
  else m z

theorem rewireChart_on (e : I × P → Ω) (he : MeasurableEmbedding e)
    (σ : I → I) (m : Ω → Ω) (i : I) (p : P) :
    rewireChart e he σ m (e (i,p)) = e (σ i,p) := by
  simp only [rewireChart,dite_eq_left (mem_range_self (i,p)),MeasurableEmbedding.equivRange_symm_apply_mk]

theorem rewireChart_off (e : I × P → Ω) (he : MeasurableEmbedding e)
    (σ : I → I) (m : Ω → Ω) {z : Ω} (hz : z ∉ range e) :
    rewireChart e he σ m z = m z := dite_eq_right hz

theorem rewireChart_measurable (e : I × P → Ω) (he : MeasurableEmbedding e)
    (σ : I → I) (hσ : Measurable σ) (m : Ω → Ω) (hm : Measurable m) :
    Measurable (rewireChart e he σ m) :=
  (he.measurable.comp
    ((hσ.comp measurable_fst).prodMk measurable_snd |>.comp he.equivRange.symm.measurable)).dite
      (hm.comp measurable_subtype_coe) he.measurableSet_range

theorem rewireChart_involutive (e : I × P → Ω) (he : MeasurableEmbedding e)
    (σ τ : I → I) (hσ : Involutive σ) (m : Ω → Ω) (hm : Involutive m)
    (hOld : ∀ i p, m (e (i,p))=e (τ i,p)) :
    Involutive (rewireChart e he σ m) := by
  intro x
  by_cases hx : x ∈ range e
  · obtain ⟨⟨i,p⟩,rfl⟩ := hx
    rw [rewireChart_on,rewireChart_on,hσ]
  · have hmx : m x ∉ range e := by
      rintro ⟨⟨i,p⟩,hej⟩
      have h := congrArg m hej
      rw [hm,hOld] at h
      exact hx ⟨(τ i,p),h⟩
    rw [rewireChart_off _ _ _ _ hx,rewireChart_off _ _ _ _ hmx,hm]

theorem rewireChart_legal {R : Ω → Ω → Prop} (e : I × P → Ω)
    (he : MeasurableEmbedding e) (σ : I → I) (m : Ω → Ω)
    (hOld : ∀ x, m x≠x → R x (m x))
    (hNew : ∀ i p, σ i≠i → R (e (i,p)) (e (σ i,p))) :
    ∀ x, rewireChart e he σ m x≠x → R x (rewireChart e he σ m x) := by
  intro x
  by_cases h : x∈range e
  · obtain ⟨⟨i,p⟩,rfl⟩ := h
    rw [rewireChart_on]
    exact fun hn => hNew i p (fun h => hn (congrArg (fun j => e (j,p)) h))
  · rw [rewireChart_off _ _ _ _ h]
    exact hOld x

noncomputable def chartSlot (e : I × P → Ω) (i : I) : Set Ω :=
  range (fun p => e (i,p))

theorem chartSlot_pairwise (e : I × P → Ω) (he : Injective e) :
    Pairwise (Disjoint on chartSlot e) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
  exact hij (congrArg Prod.fst (he hb)).symm

theorem chartSlot_measurable [MeasurableSingletonClass I]
    (e : I × P → Ω) (he : MeasurableEmbedding e) (i : I) :
    MeasurableSet (chartSlot e i) := by
  have hE : chartSlot e i = e '' ({i} ×ˢ (univ : Set P)) := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨(i,p),by simp,rfl⟩
    · rintro ⟨⟨j,p⟩,h,rfl⟩
      have hj : j=i := h.1
      exact ⟨p,hj ▸ rfl⟩
  rw [hE]
  exact he.measurableSet_image.mpr ((measurableSet_singleton i).prod MeasurableSet.univ)

section FiniteSlots
variable [Fintype I] [MeasurableSingletonClass I] [MeasurableEq Ω]

noncomputable def chartGainSlots (σ τ : I → I) : Finset I :=
  Finset.univ.filter (fun i => τ i=i ∧ σ i≠i)

theorem chartSlot_union_mass (μ : Measure Ω) (e : I × P → Ω)
    (he : MeasurableEmbedding e) (J : Finset I) (w : ℝ≥0∞)
    (hMass : ∀ i, μ (chartSlot e i)=w) :
    μ (⋃ i ∈ J, chartSlot e i)=(J.card : ℝ≥0∞)*w := by
  rw [measure_biUnion_finset (fun i _ j _ h => chartSlot_pairwise e he.injective h)
    (fun i _ => chartSlot_measurable e he i)]
  simp only [hMass,Finset.sum_const,nsmul_eq_mul]

theorem rewireChart_gain_and_changed_mass (μ : Measure Ω) (e : I × P → Ω)
    (he : MeasurableEmbedding e) (σ τ : I → I) (m : Ω → Ω)
    (_hm : Measurable m) (hOld : ∀ i p, m (e (i,p))=e (τ i,p))
    (hFixed : ∀ i, σ i=i → τ i=i) (w : ℝ≥0∞)
    (hMass : ∀ i, μ (chartSlot e i)=w) :
    let f := rewireChart e he σ m
    μ {x | f x≠x} = μ {x | m x≠x} +
      ((chartGainSlots σ τ).card : ℝ≥0∞)*w ∧
    μ {x | f x≠m x} ≤ (Fintype.card I : ℝ≥0∞)*w := by
  classical
  let f := rewireChart e he σ m
  let J := chartGainSlots σ τ
  let W := ⋃ i ∈ J, chartSlot e i
  have hW : MeasurableSet W := MeasurableSet.biUnion J.countable_toSet
    (fun i _ => chartSlot_measurable e he i)
  have hslot (g : I → I) (i : I) (p : P) : e (g i,p) ≠ e (i,p) ↔ g i≠i :=
    ⟨fun h hj => h (congrArg (fun j => e (j,p)) hj),fun h he' => h (congrArg Prod.fst (he.injective he'))⟩
  have hmono : {x | m x≠x} ⊆ {x | f x≠x} := by
    intro x hx
    by_cases h : x ∈ range e
    · obtain ⟨⟨i,p⟩,rfl⟩ := h
      change m (e (i,p))≠e (i,p) at hx
      rw [hOld,hslot] at hx
      change rewireChart e he σ m (e (i,p))≠e (i,p)
      rw [rewireChart_on,hslot]
      exact fun h => hx (hFixed i h)
    · change rewireChart e he σ m x≠x
      rwa [rewireChart_off _ _ _ _ h]
  have hEq : {x | f x≠x} = {x | m x≠x} ∪ W := by
    ext x
    constructor
    · intro h
      by_cases hm' : m x≠x
      · exact Or.inl hm'
      · right
        have hR : x ∈ range e := Classical.byContradiction
          (fun hR => h (by change rewireChart e he σ m x=x; rw [rewireChart_off _ _ _ _ hR]; simpa using hm'))
        obtain ⟨⟨i,p⟩,rfl⟩ := hR
        have hn : σ i≠i := (hslot σ i p).mp (rewireChart_on e he σ m i p ▸ h)
        have ho : τ i=i := Classical.byContradiction (fun he => hm' ((hOld i p).symm ▸ (hslot τ i p).mpr he))
        exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i,ho,hn⟩,⟨p,rfl⟩⟩⟩
    · rintro (h|h)
      · exact hmono h
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        obtain ⟨hj,p,rfl⟩ := mem_iUnion.mp hi
        change rewireChart e he σ m (e (i,p))≠e (i,p)
        rw [rewireChart_on]
        exact (hslot σ i p).mpr (Finset.mem_filter.mp hj).2.2
  have hDisj : Disjoint {x | m x≠x} W := by
    apply disjoint_left.mpr
    intro x hh hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨hj,p,rfl⟩ := mem_iUnion.mp hi
    have ho := (Finset.mem_filter.mp hj).2.1
    exact hh ((hOld i p).trans (congrArg (fun j => e (j,p)) ho))
  have hall : range e = ⋃ i ∈ (Finset.univ : Finset I), chartSlot e i := by
    ext x
    constructor
    · rintro ⟨⟨i,p⟩,rfl⟩
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_univ i,⟨p,rfl⟩⟩⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨_,p,rfl⟩ := mem_iUnion.mp hi
      exact mem_range_self (i,p)
  change μ {x | f x≠x} = μ {x | m x≠x} + _ ∧ μ {x | f x≠m x} ≤ _
  refine ⟨?_,?_⟩
  · rw [hEq,measure_union hDisj hW,chartSlot_union_mass μ e he J w hMass]
  · have hb : {x | f x≠m x} ⊆ range e := fun x hx =>
      Classical.byContradiction (fun he' => hx (rewireChart_off e he σ m he'))
    have h := measure_mono (μ:=μ) hb
    rw [hall,chartSlot_union_mass μ e he Finset.univ w hMass,Finset.card_univ] at h
    exact h

end FiniteSlots
#print axioms rewireChart_involutive
#print axioms rewireChart_gain_and_changed_mass

section ActualUndirectedFlip
variable [MeasurableEq Ω]

abbrev undirectedArity (long : Bool) : ℕ := if long then 4 else 2

def undirectedOld : (long : Bool) → Fin (undirectedArity long) → Fin (undirectedArity long)
  | false => id
  | true => fun i => if i=1 then 2 else if i=2 then 1 else i

def undirectedNew : (long : Bool) → Fin (undirectedArity long) → Fin (undirectedArity long)
  | false => fun i => i.rev
  | true => fun i => if i=0 then 1 else if i=1 then 0 else if i=2 then 3 else 2

theorem undirectedNew_involution (long : Bool) : Involutive (undirectedNew long) := by

  cases long <;> intro i <;> fin_cases i <;> rfl

theorem undirectedNew_no_fixed (long : Bool) : ∀ i, undirectedNew long i≠i := by
  cases long <;> intro i <;> fin_cases i <;> decide

theorem undirected_gain_card (long : Bool) :
    (chartGainSlots (undirectedNew long) (undirectedOld long)).card=2 := by
  cases long
  · have h : chartGainSlots (undirectedNew false) (undirectedOld false) =
        (Finset.univ : Finset (Fin 2)) := by
      ext i
      simp [chartGainSlots,undirectedOld,undirectedNew_no_fixed]
    rw [h,Finset.card_univ,Fintype.card_fin]
    rfl
  · have h : chartGainSlots (undirectedNew true) (undirectedOld true) = ({0,3} : Finset (Fin 4)) := by
      ext i
      simp only [chartGainSlots,Finset.mem_filter,Finset.mem_univ,true_and]
      fin_cases i <;> decide
    rw [h]
    decide

theorem undirected_arity_bound (long : Bool) : undirectedArity long ≤ 4 := by
  cases long <;> decide

/-- One actual disjoint measurable batch of two- or four-vertex
augmentations. The old pairings on all physical slots are required;
changes do not occur outside their union. Gain and change count are in
the original measure, not an auxiliary finite model. -/
theorem actual_undirected_augment_chart
    (long : Bool) (μ : Measure Ω) (e : Fin (undirectedArity long) × P → Ω)
    (he : MeasurableEmbedding e)
    (m : Ω → Ω) (hm : Measurable m) (hi : Involutive m)
    (R : Ω → Ω → Prop) (hOldLegal : ∀ x, m x≠x → R x (m x))
    (hOld : ∀ i p, m (e (i,p))=e (undirectedOld long i,p))
    (hNew : ∀ i p, R (e (i,p)) (e (undirectedNew long i,p)))
    (w : ℝ≥0∞) (hw : ∀ i, μ (chartSlot e i)=w) :
    ∃ f : Ω → Ω, Measurable f ∧ Involutive f ∧ (∀ x, f x≠x → R x (f x)) ∧
      (∀ i p, f (e (i,p))=e (undirectedNew long i,p)) ∧
      (∀ x ∉ range e, f x=m x) ∧
      μ {x | f x≠x} = μ {x | m x≠x} + 2*w ∧ μ {x | f x≠m x} ≤ 4*w := by
  let f := rewireChart e he (undirectedNew long) m
  have hF : ∀ i, undirectedNew long i=i → undirectedOld long i=i := fun i h =>
    False.elim (undirectedNew_no_fixed long i h)
  obtain ⟨hGain,hChange⟩ := rewireChart_gain_and_changed_mass μ e he
    (undirectedNew long) (undirectedOld long) m hm hOld hF w hw
  rw [undirected_gain_card] at hGain
  simp only [Fintype.card_fin] at hChange
  refine ⟨f,rewireChart_measurable _ _ _ (measurable_of_countable _) _ hm,
    rewireChart_involutive _ _ _ _ (undirectedNew_involution long) _ hi hOld,
    rewireChart_legal _ _ _ _ hOldLegal (fun i p _ => hNew i p),
    rewireChart_on _ _ _ _,fun _ => rewireChart_off _ _ _ _,hGain,?_⟩
  apply hChange.trans
  gcongr
  exact_mod_cast undirected_arity_bound long

end ActualUndirectedFlip
#print axioms actual_undirected_augment_chart


section CodedOrbitFlip
open InvariantsUniversality.Transport.Frontier
variable {G Ω : Type*} [Group G] [MulAction G Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]

abbrev UndirectedOrbitRequest (G : Type*) :=
  Σ long : Bool, Σ n : ℕ, (Fin (undirectedArity long) → G) ×
    (Fin (undirectedArity long) → Fin n → Bool)

def requestVertex (q : UndirectedOrbitRequest G) (x : Ω) (i : Fin (undirectedArity q.1)) : Ω :=
  q.2.2.1 i • x

def requestStarts (B : ℕ → Set Ω) (q : UndirectedOrbitRequest G)
    (R : Ω → Ω → Prop) (m : Ω → Ω) : Set Ω :=
  {x | Injective q.2.2.2 ∧ ∀ i,
    requestVertex q x i ∈ prefixAddressCell B (q.2.2.2 i) ∧
    m (requestVertex q x i)=requestVertex q x (undirectedOld q.1 i) ∧
    R (requestVertex q x i) (requestVertex q x (undirectedNew q.1 i))}

theorem requestStarts_measurable (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (q : UndirectedOrbitRequest G) (R : Ω → Ω → Prop)
    (hR : MeasurableSet {p : Ω × Ω | R p.1 p.2}) (m : Ω → Ω) (hm : Measurable m)
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x)) :
    MeasurableSet (requestStarts B q R m) := by
  have he : requestStarts B q R m = {x : Ω | Injective q.2.2.2} ∩ ⋂ i,
      {x | requestVertex q x i ∈ prefixAddressCell B (q.2.2.2 i)} ∩
      {x | m (requestVertex q x i)=requestVertex q x (undirectedOld q.1 i)} ∩
      {x | R (requestVertex q x i) (requestVertex q x (undirectedNew q.1 i))} := by
    ext x
    simp only [requestStarts,Set.mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact and_congr Iff.rfl (forall_congr' fun _ => and_assoc.symm)
  rw [he]
  have hconst : MeasurableSet {x : Ω | Injective q.2.2.2} := by
    by_cases hj : Injective q.2.2.2 <;> simp [hj]
  refine hconst.inter (MeasurableSet.iInter (fun i => ?_))
  refine ((hAction _ (measurableSet_prefixAddressCell B hB _)).inter
    (measurableSet_eq_fun (hm.comp (hAction _)) (hAction _))).inter ((hAction _).prodMk (hAction _) hR)

theorem smul_injective_actual (g : G) : Injective (fun x : Ω => g • x) := by
  intro x y he
  have h := congrArg (fun z : Ω => g⁻¹ • z) he
  simpa only [← mul_smul,inv_mul_cancel,one_smul] using h

/-- For one actual indexed request process all currently legal starts:
distinct finite-prefix cells make the occurrences disjoint, and each
physical slot is translated by a measure-preserving group element. -/
theorem all_legal_starts_one_undirected_flip
    (μ : Measure Ω) (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (q : UndirectedOrbitRequest G) (R : Ω → Ω → Prop)
    (hR : MeasurableSet {p : Ω × Ω | R p.1 p.2}) (m : Ω → Ω) (hm : Measurable m)
    (hi : Involutive m) (hLegal : ∀ x, m x≠x → R x (m x))
    (hOrb : ∀ x, ∃ g : G, m x=g • x)
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ) :
    ∃ f : Ω → Ω, Measurable f ∧ Involutive f ∧ (∀ x, f x≠x → R x (f x)) ∧
      (∀ x, ∃ g : G, f x=g • x) ∧
      (∀ x ∈ requestStarts B q R m, ∀ i,
        f (requestVertex q x i)=requestVertex q x (undirectedNew q.1 i)) ∧
      μ {x | f x≠x} = μ {x | m x≠x} + 2* μ (requestStarts B q R m) ∧
      μ {x | f x≠m x} ≤ 4* μ (requestStarts B q R m) := by
  classical
  let D := requestStarts B q R m
  have hD : MeasurableSet D := requestStarts_measurable B hB q R hR m hm hAction
  let _ : StandardBorelSpace D := hD.standardBorel
  let e (z : Fin (undirectedArity q.1) × D) := requestVertex q z.2.1 z.1
  have hem : Measurable e := by
    intro U hU
    have he : e ⁻¹' U = ⋃ i : Fin (undirectedArity q.1),
      ({i} : Set (Fin (undirectedArity q.1))) ×ˢ ((fun z : D => requestVertex q z.1 i) ⁻¹' U) := by
      ext z
      constructor
      · intro hz
        exact mem_iUnion.mpr ⟨z.1,rfl,hz⟩
      · intro hz
        obtain ⟨i,hi,hu⟩ := mem_iUnion.mp hz
        change requestVertex q z.2.1 z.1 ∈ U
        rw [show z.1=i from hi]
        exact hu
    rw [he]
    exact MeasurableSet.iUnion (fun i => (measurableSet_singleton i).prod
      (((hAction (q.2.2.1 i)).comp measurable_subtype_coe) hU))
  have hei : Injective e := by
    intro a b h
    have ha := (a.2.2.2 a.1).1
    have hb := (b.2.2.2 b.1).1
    change e a ∈ prefixAddressCell B (q.2.2.2 a.1) at ha
    change e b ∈ prefixAddressCell B (q.2.2.2 b.1) at hb
    have H : q.2.2.2 a.1 = q.2.2.2 b.1 := Classical.byContradiction (fun hn =>
      (Set.disjoint_left.mp (different_addresses_disjoint B hn)) ha (h.symm ▸ hb))
    have he : a.1=b.1 := a.2.2.1 H
    have he' : a.2=b.2 := by
      apply Subtype.ext
      apply smul_injective_actual (q.2.2.1 a.1)
      change e a = requestVertex q b.2.1 a.1
      rw [he]
      exact h
    exact Prod.ext he he'
  have hE : MeasurableEmbedding e := hem.measurableEmbedding hei
  have hMass (i : Fin (undirectedArity q.1)) : μ (chartSlot e i)=μ D := by
    have hPre : (fun x : Ω => q.2.2.1 i • x) ⁻¹' chartSlot e i = D := by
      ext x
      constructor
      · rintro ⟨y,hy⟩
        exact (smul_injective_actual (q.2.2.1 i) hy) ▸ y.2
      · intro hx
        exact ⟨⟨x,hx⟩,rfl⟩
    calc
      _ = (μ.map (fun x : Ω => q.2.2.1 i • x)) (chartSlot e i) := by rw [hPres]
      _ = _ := by rw [Measure.map_apply (hAction _) (chartSlot_measurable e hE i),hPre]
  obtain ⟨f,hf,hI,hL,hUse,hOff,hGain,hChange⟩ := actual_undirected_augment_chart q.1 μ e hE
    m hm hi R hLegal (fun i x => (x.2.2 i).2.1) (fun i x => (x.2.2 i).2.2) (μ D) hMass
  refine ⟨f,hf,hI,hL,?_,fun x hx i => hUse i ⟨x,hx⟩,hGain,hChange⟩
  intro x
  by_cases hx : x ∈ range e
  · obtain ⟨⟨i,z⟩,rfl⟩ := hx
    refine ⟨q.2.2.1 (undirectedNew q.1 i) * (q.2.2.1 i)⁻¹,?_⟩
    rw [hUse]
    change q.2.2.1 (undirectedNew q.1 i) • z.1 =
      (q.2.2.1 (undirectedNew q.1 i) * (q.2.2.1 i)⁻¹) • (q.2.2.1 i • z.1)
    rw [← mul_smul, mul_assoc,inv_mul_cancel,mul_one]
  · rw [hOff x hx]
    exact hOrb x

end CodedOrbitFlip
#print axioms all_legal_starts_one_undirected_flip


section UndirectedSweep
open Filter InvariantsUniversality.Transport.Frontier
open scoped BigOperators
variable {G Ω : Type*} [Group G] [Countable G] [MulAction G Ω]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]

private structure OrbitMate (R : Ω → Ω → Prop) where
  map : Ω → Ω
  measurable_map : Measurable map
  involution : Involutive map
  legal : ∀ x, map x≠x → R x (map x)
  along : ∀ x, ∃ g : G, map x=g • x

set_option maxHeartbeats 1800000 in
/-- Simultaneously exhaust every coded one-edge and three-edge augmenting test.
On one invariant conull domain, no coded request is still legal.
The map is an actual Borel involution in the original group orbits. -/
theorem exists_borel_undirected_terminal_sweep
    (μ : Measure Ω) [IsFiniteMeasure μ] (x₀ : Ω)
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (R : Ω → Ω → Prop) (hR : MeasurableSet {p : Ω × Ω | R p.1 p.2})
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ) :
    ∃ m : Ω → Ω, Measurable m ∧ Involutive m ∧ (∀ x, m x≠x → R x (m x)) ∧
      (∀ x, ∃ g : G, m x=g • x) ∧
      ∃ C : Set Ω, MeasurableSet C ∧ (∀ᵐ x ∂μ, x ∈ C) ∧
        (∀ (g : G) (x : Ω), g • x ∈ C ↔ x ∈ C) ∧
        ∀ (q : UndirectedOrbitRequest G) x, x ∈ C → x ∉ requestStarts B q R m := by
  classical
  let _ : Nonempty (UndirectedOrbitRequest G) := ⟨⟨false,0,fun _ => 1,fun _ => Fin.elim0⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (UndirectedOrbitRequest G)
  let req (n : ℕ) := e (slotSweepType n)
  let M := OrbitMate (G:=G) R
  have hStep (q : UndirectedOrbitRequest G) (m : M) :
      ∃ f : M,
        (∀ x ∈ requestStarts B q R m.map, ∀ i,
          f.map (requestVertex q x i)=requestVertex q x (undirectedNew q.1 i)) ∧
        μ {x | f.map x≠x} = μ {x | m.map x≠x} + 2* μ (requestStarts B q R m.map) ∧
        μ {x | f.map x≠m.map x} ≤ 4* μ (requestStarts B q R m.map) := by
    obtain ⟨f,hf,hi,hl,ho,hUse,hGain,hCost⟩ :=
      all_legal_starts_one_undirected_flip μ B hB q R hR m.map m.measurable_map
      m.involution m.legal m.along hAction hPres
    exact ⟨⟨f,hf,hi,hl,ho⟩,hUse,hGain,hCost⟩
  choose step hstep using hStep
  let zero : M := ⟨id,measurable_id,(fun _ => rfl),fun x h => (h rfl).elim,fun x => ⟨1,(one_smul G x).symm⟩⟩
  let P : ℕ → M := Nat.rec zero (fun n m => step (req n) m)
  let s (n : ℕ) := (P n).map
  have hs (n : ℕ) : Measurable (s n) := (P n).measurable_map
  let K (n : ℕ) := μ {x | s (n+1) x≠s n x}
  let W (n : ℕ) := μ {x | s n x≠x}
  let H (n : ℕ) := μ (requestStarts B (req n) R (s n))
  have hD (n : ℕ) : MeasurableSet {x | s (n+1) x≠s n x} := by
    change MeasurableSet ({x | s (n+1) x=s n x}ᶜ)
    exact (measurableSet_eq_fun (hs (n+1)) (hs n)).compl
  have hGain (n : ℕ) : W (n+1) = W n + 2*H n := (hstep (req n) (P n)).2.1
  have hCost (n : ℕ) : K n ≤ 4*H n := (hstep (req n) (P n)).2.2
  have hsBound (n : ℕ) : ∑ i ∈ Finset.range n, K i ≤ 2*W n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ,hGain,mul_add,← mul_assoc]
        exact add_le_add ih (by simpa only [show (2 : ℝ≥0∞)*2=4 by norm_num] using hCost n)
  have hSum : (∑' n, K n) ≠ ⊤ := by
    have h := ENNReal.tsum_le_of_sum_range_le (fun n => (hsBound n).trans
      (mul_le_mul_right (measure_mono (Set.subset_univ _)) _))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (measure_ne_top μ _)) h
  obtain ⟨g,hg,_,_,hgAE⟩ := exists_measurable_stable_sweep_limit μ s hs x₀ hD hSum
  let C₀ := {x | ∀ᶠ n in atTop, s n x=g x}
  have hC₀ : MeasurableSet C₀ := by
    have h : C₀ = ⋃ N : ℕ, ⋂ n : ℕ, if N≤n then {x | s n x=g x} else univ := by
      ext x
      change (∀ᶠ n in atTop, s n x=g x) ↔ _
      rw [eventually_atTop]
      simp only [mem_iUnion,mem_iInter]
      apply exists_congr
      intro N
      constructor
      · intro hp n
        split_ifs with hn
        · exact hp n hn
        · exact mem_univ _
      · intro hp n hn
        simpa only [ite_eq_left hn, Set.mem_ofPred_eq] using hp n
    rw [h]
    apply MeasurableSet.iUnion
    intro N
    apply MeasurableSet.iInter
    intro n
    split_ifs
    · exact measurableSet_eq_fun (hs n) hg
    · exact MeasurableSet.univ
  obtain ⟨C,hC,hCA,hSub,hInv⟩ := orbit_invariant_conull_core μ C₀ hC₀ hgAE hAction
    (fun a => (hPres a).symm ▸ Measure.AbsolutelyContinuous.rfl)
  let m (x : Ω) := if x∈C then g x else x
  have hm : Measurable m := hg.ite hC measurable_id
  have hAt (x : Ω) (hx : x∈C) : ∀ᶠ n in atTop, s n x=m x := by
    simpa only [m,ite_eq_left hx] using (show ∀ᶠ n in atTop, s n x=g x from hSub hx)
  have hOrb (x : Ω) : ∃ a : G, m x=a • x := by
    by_cases hx : x∈C
    · obtain ⟨n,hn⟩ := (hAt x hx).exists
      rw [← hn]
      exact (P n).along x
    · exact ⟨1,(ite_eq_right hx).trans (one_smul G x).symm⟩
  refine ⟨m,hm,?_,?_,hOrb,C,hC,hCA,hInv,?_⟩
  · intro x
    by_cases hx : x∈C
    · obtain ⟨a,ha⟩ := hOrb x
      have hy : m x∈C := ha.symm ▸ (hInv a x).mpr hx
      obtain ⟨n,hn,hn'⟩ := ((hAt x hx).and (hAt (m x) hy)).exists
      rw [← hn',← hn]
      exact (P n).involution x
    · have h : m x=x := ite_eq_right hx
      rw [h,h]
  · intro x hx
    have hC' : x∈C := by_contra fun h => hx (ite_eq_right h)
    obtain ⟨n,hn⟩ := (hAt x hC').exists
    rw [← hn] at hx ⊢
    exact (P n).legal x hx
  · intro q x hx Hq
    have hV (i : Fin (undirectedArity q.1)) : requestVertex q x i∈C := (hInv _ x).mpr hx
    have hAll : ∀ᶠ n in atTop, ∀ i, s n (requestVertex q x i)=m (requestVertex q x i) :=
      eventually_all.mpr (fun i => hAt _ (hV i))
    obtain ⟨N,hN⟩ := eventually_atTop.mp hAll
    obtain ⟨code,hcode⟩ := he q
    obtain ⟨n,hn,hType⟩ := slotSweepType_fair code N
    have hReq : req n=q := by unfold req; rw [hType,hcode]
    have Hn : x ∈ requestStarts B (req n) R (s n) := by
      rw [hReq]
      refine ⟨Hq.1,fun i => ⟨(Hq.2 i).1,?_,(Hq.2 i).2.2⟩⟩
      rw [hN n hn i]
      exact (Hq.2 i).2.1
    have hNew (i : Fin (undirectedArity q.1)) :
        m (requestVertex q x i)=requestVertex q x (undirectedNew q.1 i) := by
      have heq := (hstep (req n) (P n)).1 x Hn
      change ∀ i, s (n+1) (requestVertex (req n) x i)=_ at heq
      rw [hReq] at heq
      exact (hN (n+1) (hn.trans (Nat.le_succ n)) i).symm.trans (heq i)
    have h0 : ∃ i : Fin (undirectedArity q.1), undirectedOld q.1 i=i := by
      generalize hq : q.1=long
      cases long
      · exact ⟨0,rfl⟩
      · exact ⟨0,rfl⟩
    obtain ⟨i,hi⟩ := h0
    have hEq := ((Hq.2 i).2.1).symm.trans (hNew i)
    rw [hi] at hEq
    have hAd (j : Fin (undirectedArity q.1)) :=
      (Hq.2 j).1
    have hj : q.2.2.2 i = q.2.2.2 (undirectedNew q.1 i) := Classical.byContradiction (fun hn =>
      (Set.disjoint_left.mp (different_addresses_disjoint B hn)) (hAd i) (hEq.symm ▸ hAd _))
    exact undirectedNew_no_fixed q.1 i (Hq.1 hj).symm

end UndirectedSweep
#print axioms exists_borel_undirected_terminal_sweep


section ActualAugmentingPaths
open InvariantsUniversality.Transport.Frontier
variable {G Ω : Type*} [Group G] [Countable G] [MulAction G Ω]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- The coded tests exhaust literal undirected paths of length one or
three, without replacing the given action by a product on abstract
slots. Starting at an anchor in the conull invariant set suffices. -/
theorem exists_borel_terminal_for_all_actual_paths
    (μ : Measure Ω) [IsFiniteMeasure μ] (x₀ : Ω)
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (hSep : ∀ x y : Ω, x≠y → ∃ i, ¬ (x ∈ B i ↔ y ∈ B i))
    (R : Ω → Ω → Prop) (hR : MeasurableSet {p : Ω × Ω | R p.1 p.2})
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ) :
    ∃ m : Ω → Ω, Measurable m ∧ Involutive m ∧ (∀ x, m x≠x → R x (m x)) ∧
      (∀ x, ∃ g : G, m x=g • x) ∧
      ∃ C : Set Ω, MeasurableSet C ∧ (∀ᵐ x ∂μ, x ∈ C) ∧
        (∀ (g : G) (x : Ω), g • x ∈ C ↔ x ∈ C) ∧
        ∀ (long : Bool) x, x ∈ C → ∀ v : Fin (undirectedArity long) → Ω,
          Injective v → (∀ i, ∃ a : G, v i=a • x) →
          (∀ i, m (v i)=v (undirectedOld long i)) →
          (∀ i, R (v i) (v (undirectedNew long i))) → False := by
  obtain ⟨m,hm,hi,hl,ho,C,hC,hμ,hInv,h⟩ :=
    exists_borel_undirected_terminal_sweep μ x₀ B hB R hR hAction hPres
  refine ⟨m,hm,hi,hl,ho,C,hC,hμ,hInv,?_⟩
  intro long x hx v hInj hOrbit hOld hNew
  obtain ⟨n,hn⟩ := finite_positions_separated_by_prefix B hSep v hInj
  choose a ha using hOrbit
  let q : UndirectedOrbitRequest G := ⟨long,n,a,fun i => prefixAddress B n (v i)⟩
  apply h q x hx
  refine ⟨hn,fun i => ?_⟩
  have hV (j : Fin (undirectedArity long)) : requestVertex q x j=v j := (ha j).symm
  rw [hV,hV,hV]
  exact ⟨by simp [prefixAddressCell,q],hOld i,hNew i⟩

end ActualAugmentingPaths
#print axioms exists_borel_terminal_for_all_actual_paths


section MultipartiteOrbitTerminal
variable {G Ω : Type*} [Group G] [MulAction G Ω]

def PhysicalOrbit (x y : Ω) : Prop := ∃ g : G, y=g • x

theorem physicalOrbit_refl (x : Ω) : PhysicalOrbit (G:=G) x x :=
  ⟨1,(one_smul G x).symm⟩

theorem physicalOrbit_symm {x y : Ω} (h : PhysicalOrbit (G:=G) x y) :
    PhysicalOrbit (G:=G) y x := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g⁻¹,by rw [← mul_smul,inv_mul_cancel,one_smul]⟩

theorem physicalOrbit_trans {x y z : Ω} (h : PhysicalOrbit (G:=G) x y)
    (h' : PhysicalOrbit (G:=G) y z) : PhysicalOrbit (G:=G) x z := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨k,rfl⟩ := h'
  exact ⟨k*g,(mul_smul _ _ _).symm⟩

def orbitMultipartiteEdge (E : Setoid Ω) (x y : Ω) : Prop := PhysicalOrbit (G:=G) x y ∧ ¬ E.r x y

theorem orbitMultipartiteEdge_symm (E : Setoid Ω) {x y : Ω}
    (h : orbitMultipartiteEdge (G:=G) E x y) : orbitMultipartiteEdge (G:=G) E y x :=
  ⟨physicalOrbit_symm h.1,fun he => h.2 (E.symm he)⟩

set_option maxHeartbeats 1200000 in
theorem orbit_no_actual_augments_means_terminal (E : Setoid Ω) (a : Ω) (m : Ω → Ω)
    (hi : Involutive m) (hLegal : ∀ z, m z≠z → orbitMultipartiteEdge (G:=G) E z (m z))
    (hNone : ∀ (long : Bool) (v : Fin (undirectedArity long) → Ω),
      Injective v → (∀ i, PhysicalOrbit (G:=G) a (v i)) →
      (∀ i, m (v i)=v (undirectedOld long i)) →
      (∀ i, orbitMultipartiteEdge (G:=G) E (v i) (v (undirectedNew long i))) → False) :
    (∀ x y, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
      m x=x → m y=y → E.r x y) ∧
    (∀ x y u, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y → PhysicalOrbit (G:=G) a u →
      x≠y → m x=x → m y=y → m u≠u →
      ¬ E.r x u → ¬ E.r (m u) y → False) := by
  classical
  constructor
  · intro x y hx hy hxx hyy
    by_contra hn
    have hxy : x≠y := fun e => hn (e ▸ E.refl x)
    have hR : orbitMultipartiteEdge (G:=G) E x y := ⟨physicalOrbit_trans (physicalOrbit_symm hx) hy,hn⟩
    let v (i : Fin 2) := if i=0 then x else y
    have hI : Injective v := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [v,ne_comm]
    apply hNone false v hI
    · intro i
      fin_cases i <;> first | exact hx | exact hy
    · intro i
      fin_cases i <;> first | exact hxx | exact hyy
    · intro i
      fin_cases i <;> first | exact hR | exact orbitMultipartiteEdge_symm E hR
  · intro x y u hx hy hu hxy hxx hyy hmu hxu hvy
    let z := m u
    have hzu : z≠u := hmu
    have hux : u≠x := fun hh => hmu (congrArg m hh |>.trans (hxx.trans hh.symm))
    have huy : u≠y := fun hh => hmu (congrArg m hh |>.trans (hyy.trans hh.symm))
    have hzx : z≠x := fun hh => hux (hi.injective (hh.trans hxx.symm))
    have hzy : z≠y := fun hh => huy (hi.injective (hh.trans hyy.symm))
    have hz : PhysicalOrbit (G:=G) a z := physicalOrbit_trans hu (hLegal u hmu).1
    have hR₁ : orbitMultipartiteEdge (G:=G) E x u :=
      ⟨physicalOrbit_trans (physicalOrbit_symm hx) hu,hxu⟩
    have hR₂ : orbitMultipartiteEdge (G:=G) E z y :=
      ⟨physicalOrbit_trans (physicalOrbit_symm hz) hy,hvy⟩
    let v (i : Fin 4) := if i=0 then x else if i=1 then u else if i=2 then z else y
    have hI : Injective v := by
      intro i j h
      fin_cases i <;> fin_cases j <;> dsimp [v] at h ⊢ <;> simp_all [ne_comm]
    apply hNone true v hI
    · intro i
      fin_cases i <;> first | exact hx | exact hu | exact hz | exact hy
    · intro i
      fin_cases i <;> first | exact hxx | exact hyy | rfl | exact hi u
    · intro i
      fin_cases i <;> first | exact hR₁ | exact hR₂ | exact orbitMultipartiteEdge_symm E hR₁ |
        exact orbitMultipartiteEdge_symm E hR₂

end MultipartiteOrbitTerminal
#print axioms orbit_no_actual_augments_means_terminal


section CountableMultipartiteSweep
open InvariantsUniversality.Transport.Frontier InvariantsUniversality.Transport.Transfer
variable {G Ω : Type*} [Group G] [Countable G] [MulAction G Ω]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]

theorem countable_orbit_borel_bijection_preserves
    (μ : Measure Ω) (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ) (t : Ω → Ω)
    (ht : Measurable t) (hBij : Bijective t) (hOrb : ∀ x, PhysicalOrbit (G:=G) x (t x)) :
    MeasurePreserving t μ μ := by
  obtain ⟨e,he⟩ := exists_surjective_nat G
  let p (n : ℕ) (x : Ω) := e n • x
  obtain ⟨D,hD,hDD,hDU,hAgree⟩ :=
    first_translator_partition t ht univ MeasurableSet.univ p (fun n => hAction (e n))
      (fun x _ => by
        obtain ⟨g,hg⟩ := hOrb x
        obtain ⟨n,rfl⟩ := he g
        exact ⟨n,hg⟩)
  let V (n : ℕ) := t '' D n
  have hV (n : ℕ) : MeasurableSet (V n) := (ht.measurableEmbedding hBij.1).measurableSet_image.mpr (hD n)
  have hVD : Pairwise (Disjoint on V) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hh⟩
    exact (disjoint_left.mp (hDD hij)) hx (hBij.1 hh ▸ hy)
  have hVU : (⋃ n, V n) = univ := by
    change (⋃ n, t '' D n) = univ
    rw [← image_iUnion,hDU,image_univ,hBij.2.range_eq]
  have hImage (n : ℕ) : p n '' D n = V n := image_congr (fun x hx => (hAgree n x hx).symm)
  simpa only [Measure.restrict_univ] using piecewise_actual_action_preserves_restriction μ
    (fun g => ⟨hAction g,hPres g⟩) D V hD hV e hDU hVU hDD hVD hImage t ht hAgree

theorem orbitMultipartiteEdge_borel (E : Setoid Ω)
    (hE : MeasurableSet {z : Ω × Ω | E.r z.1 z.2})
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x)) :
    MeasurableSet {z : Ω × Ω | orbitMultipartiteEdge (G:=G) E z.1 z.2} := by
  have he : {z : Ω × Ω | orbitMultipartiteEdge (G:=G) E z.1 z.2} =
      (⋃ g : G, {z : Ω × Ω | z.2=g • z.1}) ∩ {z : Ω × Ω | E.r z.1 z.2}ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq,mem_inter_iff,mem_compl_iff,mem_iUnion]
    rfl
  rw [he]
  exact (MeasurableSet.iUnion (fun g : G =>
    measurableSet_eq_fun measurable_snd ((hAction g).comp measurable_fst))).inter hE.compl

set_option maxHeartbeats 1500000 in
theorem countable_pmp_terminal_multipartite_matching
    (μ : Measure Ω) [IsFiniteMeasure μ] (x₀ : Ω)
    (E : Setoid Ω) (hE : MeasurableSet {z : Ω × Ω | E.r z.1 z.2})
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ) :
    ∃ m : Ω → Ω, MeasurePreserving m μ μ ∧ Involutive m ∧
      (∀ x, PhysicalOrbit (G:=G) x (m x)) ∧
      (∀ x, m x≠x → ¬ E.r x (m x)) ∧
      ∃ C : Set Ω, MeasurableSet C ∧ (∀ᵐ x ∂μ, x ∈ C) ∧
        (∀ (g : G) (x : Ω), g • x ∈ C ↔ x ∈ C) ∧
        ∀ a ∈ C,
          (∀ x y, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
            m x=x → m y=y → E.r x y) ∧
          (∀ x y u, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
            PhysicalOrbit (G:=G) a u → x≠y → m x=x → m y=y → m u≠u →
            ¬ E.r x u → ¬ E.r (m u) y → False) := by
  obtain ⟨B,hB,hSep⟩ := exists_seq_separating Ω MeasurableSet.univ univ
  have hsep (x y : Ω) (hn : x≠y) : ∃ i, ¬ (x ∈ B i ↔ y ∈ B i) := by
    by_contra! he
    exact hn (hSep x (mem_univ x) y (mem_univ y) he)
  obtain ⟨m,hm,hI,hl,ho,C,hC,hμ,hInv,hSweep⟩ := exists_borel_terminal_for_all_actual_paths μ x₀
    B hB hsep (orbitMultipartiteEdge (G:=G) E) (orbitMultipartiteEdge_borel E hE hAction) hAction hPres
  refine ⟨m,countable_orbit_borel_bijection_preserves μ hAction hPres m hm hI.bijective ho,
    hI,ho,fun x hx => (hl x hx).2,C,hC,hμ,hInv,?_⟩
  exact fun a ha => orbit_no_actual_augments_means_terminal E a m hI hl (fun long => hSweep long a ha)

end CountableMultipartiteSweep
#print axioms countable_pmp_terminal_multipartite_matching


section CountableReadoutChoice
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Fixed countable test bank; select an actual successful reading on
its union and use a Borel default elsewhere. -/
theorem exists_countable_borel_reading (D : ℕ → Set X) (hD : ∀ n, MeasurableSet (D n))
    (read : ℕ → X → Y) (hread : ∀ n, Measurable (read n))
    (fallback : X → Y) (hf : Measurable fallback) :
    ∃ f : X → Y, Measurable f ∧
      (∀ x ∈ ⋃ n, D n, ∃ n, x ∈ D n ∧ f x=read n x) ∧
      (∀ x ∉ ⋃ n, D n, f x=fallback x) := by
  classical
  let C := disjointed D
  have hC (n : ℕ) : MeasurableSet (C n) := MeasurableSet.disjointed hD n
  have hEq : (⋃ n, C n) = ⋃ n, D n := iUnion_disjointed
  let f (x : X) : Y := if h : ∃ n, x ∈ C n then read h.choose x else fallback x
  have hSel (x : X) (n : ℕ) (hx : x ∈ C n) : f x=read n x := by
    let ex : ∃ k, x ∈ C k := ⟨n,hx⟩
    rw [show f x = _ from dite_eq_left ex]
    congr 1
    by_contra he
    exact (Set.disjoint_left.mp (disjoint_disjointed D he)) ex.choose_spec hx
  have hOff (x : X) (hx : x ∉ ⋃ n, D n) : f x = fallback x := by
    have h : ¬∃ n, x ∈ C n := fun ⟨n,hn⟩ => hx (hEq ▸ mem_iUnion.mpr ⟨n,hn⟩)
    exact dite_eq_right h
  refine ⟨f,?_,?_,hOff⟩
  · intro V hV
    have he : f ⁻¹' V = (⋃ n, C n ∩ (read n ⁻¹' V)) ∪ ((⋃ n, D n)ᶜ ∩ fallback ⁻¹' V) := by
      ext x
      constructor
      · intro hx
        by_cases hd : x ∈ ⋃ n, D n
        · have hd' : x ∈ ⋃ n, C n := hEq.symm ▸ hd
          obtain ⟨n,hn⟩ := mem_iUnion.mp hd'
          have hz : read n x ∈ V := by rw [← hSel x n hn]; exact hx
          exact Or.inl (mem_iUnion.mpr ⟨n,hn,hz⟩)
        · have hz : fallback x ∈ V := by rw [← hOff x hd]; exact hx
          exact Or.inr ⟨hd,hz⟩
      · rintro (hx|hx)
        · obtain ⟨n,hn,hh⟩ := mem_iUnion.mp hx
          change f x ∈ V
          exact (hSel x n hn).symm ▸ (show read n x ∈ V from hh)
        · change f x ∈ V
          exact (hOff x hx.1).symm ▸ (show fallback x ∈ V from hx.2)
    rw [he]
    exact (MeasurableSet.iUnion (fun n => (hC n).inter (hread n hV))).union
      ((MeasurableSet.iUnion hD).compl.inter (hf hV))
  · intro x hx
    have hx' : x ∈ ⋃ n, C n := hEq.symm ▸ hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
    exact ⟨n,disjointed_le D n hn,hSel x n hn⟩

end CountableReadoutChoice

section GlobalTriangleSelection
variable {G Ω : Type*} [Group G] [Countable G] [MulAction G Ω]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]

def triangleRootSet (E : Setoid Ω) (m : Ω → Ω) (C : Set Ω) : Set Ω :=
  {x | x ∈ C ∧ m x=x ∧ ∃ g : G, m (g • x)≠g • x ∧
    ¬ E.r x (g • x) ∧ ¬ E.r x (m (g • x))}

theorem triangleRootSet_borel (E : Setoid Ω) (m : Ω → Ω) (hm : Measurable m)
    (hE : MeasurableSet {z : Ω × Ω | E.r z.1 z.2}) (C : Set Ω) (hC : MeasurableSet C)
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x)) :
    MeasurableSet (triangleRootSet (G:=G) E m C) := by
  let D (g : G) := {x : Ω | m (g • x)≠g • x ∧
    ¬ E.r x (g • x) ∧ ¬ E.r x (m (g • x))}
  have he : triangleRootSet (G:=G) E m C = {x | x∈C ∧ m x=x} ∩ ⋃ g, D g := by
    ext x
    simp only [triangleRootSet,Set.mem_ofPred_eq,mem_inter_iff,mem_iUnion]
    exact and_assoc.symm
  rw [he]
  refine (hC.inter (measurableSet_eq_fun hm measurable_id)).inter (MeasurableSet.iUnion fun g => ?_)
  refine (measurableSet_eq_fun (hm.comp (hAction g)) (hAction g)).compl.inter ?_
  exact ((measurable_id.prodMk (hAction g)) hE).compl.inter
    (((measurable_id.prodMk (hm.comp (hAction g))) hE).compl)

theorem triangle_root_unique_in_orbit (E : Setoid Ω) (m : Ω → Ω) (C : Set Ω)
    (hTerm : ∀ a ∈ C,
      (∀ x y, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
        m x=x → m y=y → E.r x y) ∧
      (∀ x y u, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
        PhysicalOrbit (G:=G) a u → x≠y → m x=x → m y=y → m u≠u →
        ¬ E.r x u → ¬ E.r (m u) y → False))
    {x y : Ω} (hx : x ∈ triangleRootSet (G:=G) E m C)
    (hxy : PhysicalOrbit (G:=G) x y) (hy : m y=y) : y=x := by
  obtain ⟨hC,hx,g,hu,hxu,hxv⟩ := hx
  have h := hTerm x hC
  have hExy := h.1 x y (physicalOrbit_refl x) hxy hx hy
  by_contra he
  exact h.2 x y (g • x) (physicalOrbit_refl x) hxy ⟨g,rfl⟩ (Ne.symm he) hx hy hu hxu
    (fun h => hxv (E.trans hExy (E.symm h)))

theorem triangle_root_selections_borel (E : Setoid Ω) (m : Ω → Ω) (hm : Measurable m)
    (hE : MeasurableSet {z : Ω × Ω | E.r z.1 z.2}) (C : Set Ω) (hC : MeasurableSet C)
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x)) :
    let U := triangleRootSet (G:=G) E m C
    ∃ (r u : Ω → Ω), Measurable r ∧ Measurable u ∧
      (∀ x, (∃ y ∈ U, PhysicalOrbit (G:=G) x y) → r x ∈ U ∧ PhysicalOrbit (G:=G) x (r x)) ∧
      (∀ x ∈ U, PhysicalOrbit (G:=G) x (u x) ∧ m (u x)≠u x ∧
        ¬ E.r x (u x) ∧ ¬ E.r x (m (u x))) := by
  intro U
  obtain ⟨e,he⟩ := exists_surjective_nat G
  let read (i : ℕ) (x : Ω) := e i • x
  let D (i : ℕ) := read i ⁻¹' U
  have hU : MeasurableSet U := triangleRootSet_borel E m hm hE C hC hAction
  obtain ⟨r,hr,hrAct,_⟩ := exists_countable_borel_reading D (fun i => hAction (e i) hU) read
    (fun i => hAction (e i)) id measurable_id
  let I (i : ℕ) := {x : Ω | m (read i x) ≠ read i x ∧ ¬ E.r x (read i x) ∧ ¬ E.r x (m (read i x))}
  have hI (i : ℕ) : MeasurableSet (I i) := (measurableSet_eq_fun (hm.comp (hAction (e i))) (hAction (e i))).compl.inter
    (((measurable_id.prodMk (hAction (e i))) hE).compl.inter
      (((measurable_id.prodMk (hm.comp (hAction (e i)))) hE).compl))
  obtain ⟨u,hu,huAct,_⟩ := exists_countable_borel_reading I hI read (fun i => hAction (e i)) id measurable_id
  refine ⟨r,u,hr,hu,?_,?_⟩
  · rintro x ⟨y,hy,g,rfl⟩
    obtain ⟨n,rfl⟩ := he g
    obtain ⟨i,hi,he'⟩ := hrAct x (mem_iUnion.mpr ⟨n,hy⟩)
    exact ⟨he'.symm ▸ hi,e i,he'⟩
  · intro x hx
    obtain ⟨_,_,g,hh⟩ := hx
    obtain ⟨n,rfl⟩ := he g
    obtain ⟨i,hi,he'⟩ := huAct x (mem_iUnion.mpr ⟨n,hh⟩)
    exact ⟨⟨e i,he'⟩,he'.symm ▸ hi⟩

end GlobalTriangleSelection
#print axioms triangle_root_selections_borel


section BorelTrianglePasting
variable {G Ω : Type*} [Group G] [Countable G] [MulAction G Ω]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]

noncomputable def physicalTrianglePatch (m : Ω → Ω) (x u : Ω) (z : Ω) : Ω := by
  classical
  exact if z=x then u else if z=u then m u else if z=m u then x else m z

theorem physicalTrianglePatch_certificate (E : Setoid Ω) (m : Ω → Ω)
    (hi : Involutive m) (hLegal : ∀ x, m x≠x → ¬ E.r x (m x)) {x u : Ω} (hx : m x=x)
    (hu : m u≠u) (hxu : ¬ E.r x u) (hxv : ¬ E.r x (m u)) :
    let f := physicalTrianglePatch m x u
    (∀ z, (f^[6]) z=z) ∧ (∀ z, f z≠z → ¬ E.r z (f z)) ∧
      (∀ z, f z≠z ↔ z=x ∨ m z≠z) := by
  classical
  let v := m u
  let f := physicalTrianglePatch m x u
  have hux : u≠x := fun h => hxu (h.symm ▸ E.refl x)
  have hvx : v≠x := fun h => hxv (h.symm ▸ E.refl x)
  have hvu : v≠u := hu
  have hfs : f x=u := by simp [f,physicalTrianglePatch]
  have hfu : f u=v := by simp [f,physicalTrianglePatch,hux,v]
  have hfv : f v=x := by simp [f,physicalTrianglePatch,hvx,hvu,v]
  have hvm : m v=u := hi u
  have hoff (z : Ω) (hz : z≠x) (hz' : z≠u) (hz'' : z≠v) : f z=m z := by
    simp [f,physicalTrianglePatch,hz,hz',show z≠m u from hz'']
  have hOff' (z : Ω) (hz : z≠x) (hz' : z≠u) (hz'' : z≠v) :
      f (m z)=z := by
    rw [hoff (m z)]
    · exact hi z
    · exact fun ha => hz (hi.injective (ha.trans hx.symm))
    · exact fun ha => hz'' (hi.injective (ha.trans hvm.symm))
    · exact fun ha => hz' (hi.injective ha)
  change (∀ z, (f^[6]) z=z) ∧ (∀ z, f z≠z → ¬ E.r z (f z)) ∧
    (∀ z, f z≠z ↔ z=x ∨ m z≠z)
  refine ⟨?_,?_,?_⟩
  · intro z
    by_cases hz : z=x
    · subst z
      simp only [show (6 : ℕ) = 1+1+1+1+1+1 by decide,Function.iterate_succ_apply,hfs,hfu,hfv,
        Function.iterate_zero_apply]
    by_cases hz' : z=u
    · subst z
      simp only [show (6 : ℕ) = 1+1+1+1+1+1 by decide,Function.iterate_succ_apply,hfs,hfu,hfv,
        Function.iterate_zero_apply]
    by_cases hz'' : z=v
    · subst z
      simp only [show (6 : ℕ) = 1+1+1+1+1+1 by decide,Function.iterate_succ_apply,hfs,hfu,hfv,
        Function.iterate_zero_apply]
    have h2 : (f^[2]) z=z := by
      rw [show (2 : ℕ) = 1+1 by decide,Function.iterate_succ_apply,Function.iterate_one,hoff z hz hz' hz'',
        hOff' z hz hz' hz'']
    rw [show (6 : ℕ) = 2+2+2 by decide,Function.iterate_add_apply,Function.iterate_add_apply,h2,h2,h2]
  · intro z h
    by_cases hz : z=x
    · simpa only [hz,hfs] using hxu
    by_cases hz' : z=u
    · simpa only [hz',hfu] using hLegal u hu
    by_cases hz'' : z=v
    · simp only [hz'',hfv]
      exact fun he => hxv (E.symm he)
    rw [hoff z hz hz' hz''] at h ⊢
    exact hLegal z h
  · intro z
    by_cases hz : z=x
    · subst z
      simp [hfs,hux]
    by_cases hz' : z=u
    · subst z
      simp [hfu,hux,hvu,v]
    by_cases hz'' : z=v
    · subst z
      simp [hfv,hvx,hvm,Ne.symm hvu,Ne.symm hvx]
    simp [hoff z hz hz' hz'',hz]


theorem triangle_saturation_borel (U : Set Ω) (hU : MeasurableSet U)
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x)) :
    MeasurableSet {x | ∃ y ∈ U, PhysicalOrbit (G:=G) x y} := by
  have he : {x | ∃ y ∈ U, PhysicalOrbit (G:=G) x y} = ⋃ g : G, (fun x : Ω => g • x) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,g,rfl⟩
      exact mem_iUnion.mpr ⟨g,hy⟩
    · intro hx
      obtain ⟨g,hg⟩ := mem_iUnion.mp hx
      exact ⟨g • x,hg,g,rfl⟩
  rw [he]
  exact MeasurableSet.iUnion fun g => hAction g hU

set_option maxHeartbeats 1600000 in
/-- The actual Borel order-six map, using the unique unmatched root and
a single selected bypass edge on each triangle orbit. Its violation set
is exactly the old matched set plus the physical roots. -/
theorem global_borel_triangle_patch
    (μ : Measure Ω) (E : Setoid Ω) (hE : MeasurableSet {z : Ω × Ω | E.r z.1 z.2})
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ)
    (m : Ω → Ω) (hm : Measurable m) (hi : Involutive m)
    (hOrb : ∀ x, PhysicalOrbit (G:=G) x (m x))
    (hLegal : ∀ x, m x≠x → ¬ E.r x (m x))
    (C : Set Ω) (hC : MeasurableSet C)
    (hTerm : ∀ a ∈ C,
      (∀ x y, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
        m x=x → m y=y → E.r x y) ∧
      (∀ x y u, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
        PhysicalOrbit (G:=G) a u → x≠y → m x=x → m y=y → m u≠u →
        ¬ E.r x u → ¬ E.r (m u) y → False)) :
    let U := triangleRootSet (G:=G) E m C
    ∃ f : Ω → Ω, MeasurePreserving f μ μ ∧ (∀ x, (f^[6]) x=x) ∧
      (∀ x, PhysicalOrbit (G:=G) x (f x)) ∧ (∀ x, f x≠x → ¬ E.r x (f x)) ∧
      (∀ x, f x≠x ↔ m x≠x ∨ x ∈ U) := by
  classical
  intro U
  let A := {x | ∃ y ∈ U, PhysicalOrbit (G:=G) x y}
  have hU : MeasurableSet U := triangleRootSet_borel E m hm hE C hC hAction
  have hA : MeasurableSet A := triangle_saturation_borel U hU hAction
  obtain ⟨r,u,hr,hu,hRoot,hPart⟩ := triangle_root_selections_borel E m hm hE C hC hAction
  have hAInv {x y : Ω} (h : PhysicalOrbit (G:=G) x y) : y∈A ↔ x∈A := by
    constructor
    · rintro ⟨z,hz,hyz⟩
      exact ⟨z,hz,physicalOrbit_trans h hyz⟩
    · rintro ⟨z,hz,hxz⟩
      exact ⟨z,hz,physicalOrbit_trans (physicalOrbit_symm h) hxz⟩
  have hRU {x : Ω} (hx : x∈A) : r x∈U := (hRoot x hx).1
  have hRO {x : Ω} (hx : x∈A) : PhysicalOrbit (G:=G) x (r x) := (hRoot x hx).2
  have hRconst {x y : Ω} (hx : x∈A) (h : PhysicalOrbit (G:=G) x y) : r y=r x :=
    triangle_root_unique_in_orbit E m C hTerm (hRU hx)
      (physicalOrbit_trans (physicalOrbit_symm (hRO hx)) (physicalOrbit_trans h (hRO ((hAInv h).mpr hx))))
      (hRU ((hAInv h).mpr hx)).2.1
  let J (x z : Ω) := physicalTrianglePatch m (r x) (u (r x)) z
  let f (x : Ω) := if x∈A then J x x else m x
  have hDiag : Measurable (fun x => J x x) := by
    unfold J physicalTrianglePatch
    exact (hu.comp hr).ite (measurableSet_eq_fun measurable_id hr)
      (((hm.comp (hu.comp hr)).ite (measurableSet_eq_fun measurable_id (hu.comp hr))
        (hr.ite (measurableSet_eq_fun measurable_id (hm.comp (hu.comp hr))) hm)))
  have hf : Measurable f := hDiag.ite hA hm
  have hJOrb (x z : Ω) (hx : x∈A) (hz : PhysicalOrbit (G:=G) x z) :
      PhysicalOrbit (G:=G) z (J x z) := by
    have hzr := physicalOrbit_trans (physicalOrbit_symm hz) (hRO hx)
    have hru := (hPart (r x) (hRU hx)).1
    have hzu := physicalOrbit_trans hzr hru
    unfold J physicalTrianglePatch
    split_ifs
    · exact hzu
    · exact physicalOrbit_trans hzu (hOrb _)
    · exact hzr
    · exact hOrb _
  have hfOrb (x : Ω) : PhysicalOrbit (G:=G) x (f x) := by
    by_cases hx : x∈A
    · rw [show f x=J x x from ite_eq_left hx]
      exact hJOrb x x hx (physicalOrbit_refl x)
    · rw [show f x=m x from ite_eq_right hx]
      exact hOrb x
  have hfAgree (x z : Ω) (hx : x∈A) (hz : PhysicalOrbit (G:=G) x z) : f z=J x z := by
    rw [show f z=J z z from ite_eq_left ((hAInv hz).mpr hx)]
    unfold J
    rw [hRconst hx hz]
  have hJ (x : Ω) (hx : x∈A) :
      (∀ z, ((J x)^[6]) z=z) ∧ (∀ z, J x z≠z → ¬ E.r z (J x z)) ∧
        (∀ z, J x z≠z ↔ z=r x ∨ m z≠z) := by
    obtain ⟨_,hru,hxu,hxv⟩ := hPart (r x) (hRU hx)
    exact physicalTrianglePatch_certificate E m hi hLegal (hRU hx).2.1 hru hxu hxv
  have hPow (x : Ω) : (f^[6]) x=x := by
    by_cases hx : x∈A
    · have hLoop (n : ℕ) : (f^[n]) x=((J x)^[n]) x ∧ PhysicalOrbit (G:=G) x ((f^[n]) x) := by
        induction n with
        | zero => exact ⟨rfl,physicalOrbit_refl x⟩
        | succ n ih =>
          simp only [Function.iterate_succ_apply']
          exact ⟨(hfAgree x _ hx ih.2).trans (congrArg (J x) ih.1),physicalOrbit_trans ih.2 (hfOrb _)⟩
      exact (hLoop 6).1.trans ((hJ x hx).1 x)
    · have hLoop (n : ℕ) : (f^[n]) x=(m^[n]) x ∧ PhysicalOrbit (G:=G) x ((f^[n]) x) := by
        induction n with
        | zero => exact ⟨rfl,physicalOrbit_refl x⟩
        | succ n ih =>
          have hn : (f^[n]) x ∉ A := fun h => hx ((hAInv ih.2).mp h)
          simp only [Function.iterate_succ_apply']
          exact ⟨(show f ((f^[n]) x)=m ((f^[n]) x) from ite_eq_right hn).trans (congrArg m ih.1),
            physicalOrbit_trans ih.2 (hfOrb _)⟩
      rw [(hLoop 6).1,show (6 : ℕ)=2+2+2 by decide,Function.iterate_add_apply,
        Function.iterate_add_apply]
      have h2 (z : Ω) : (m^[2]) z=z := hi z
      rw [h2,h2,h2]
  have hBij : Bijective f := by
    refine ⟨?_,?_⟩
    · apply LeftInverse.injective (g := f^[5])
      intro x
      exact hPow x
    · apply RightInverse.surjective (g := f^[5])
      intro x
      exact (Function.iterate_succ_apply' f 5 x).symm.trans (hPow x)
  refine ⟨f,countable_orbit_borel_bijection_preserves μ hAction hPres f hf hBij hfOrb,hPow,hfOrb,?_,?_⟩
  · intro x
    by_cases hx : x∈A
    · rw [show f x=J x x from ite_eq_left hx]
      exact (hJ x hx).2.1 x
    · rw [show f x=m x from ite_eq_right hx]
      exact hLegal x
  · intro x
    by_cases hx : x∈A
    · rw [show f x=J x x from ite_eq_left hx,(hJ x hx).2.2 x]
      constructor
      · rintro (h|h)
        · exact Or.inr (h.symm ▸ hRU hx)
        · exact Or.inl h
      · rintro (h|h)
        · exact Or.inr h
        · exact Or.inl (triangle_root_unique_in_orbit E m C hTerm (hRU hx)
            (physicalOrbit_symm (hRO hx)) h.2.1)
    · rw [show f x=m x from ite_eq_right hx]
      have hn : x∉U := fun h => hx ⟨x,h,physicalOrbit_refl x⟩
      simp [hn]

end BorelTrianglePasting
#print axioms global_borel_triangle_patch


section CountableMaximalScore
open InvariantsUniversality.Transport.SharpRepair
variable {G Ω : Type*} [Group G] [Countable G] [MulAction G Ω]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]

set_option maxHeartbeats 2500000 in
/-- The exact upper-bound strips on the countable component: one full
strip on perfect or triangle orbits and both complements of the
unmatched E-part on the remaining orbits. -/
theorem countable_odd_cover_certificate
    (μ : Measure Ω) (E : Setoid Ω) (hE : MeasurableSet {z : Ω × Ω | E.r z.1 z.2})
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (m f : Ω → Ω) (hm : MeasurePreserving m μ μ) (_hf : Measurable f)
    (hi : Involutive m) (hOrb : ∀ x, PhysicalOrbit (G:=G) x (m x))
    (hLegal : ∀ x, m x≠x → ¬ E.r x (m x))
    (C : Set Ω) (hC : MeasurableSet C) (hCA : ∀ᵐ x ∂μ, x∈C)
    (hInv : ∀ (g : G) (x : Ω), g • x ∈ C ↔ x ∈ C)
    (hTerm : ∀ a ∈ C,
      (∀ x y, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
        m x=x → m y=y → E.r x y) ∧
      (∀ x y u, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
        PhysicalOrbit (G:=G) a u → x≠y → m x=x → m y=y → m u≠u →
        ¬ E.r x u → ¬ E.r (m u) y → False))
    (hSuccess : ∀ x, f x≠x ↔ m x≠x ∨ x ∈ triangleRootSet (G:=G) E m C) :
    ∃ A B : Set Ω, MeasurableSet A ∧ MeasurableSet B ∧
      (∀ x ∈ C, ∀ y ∈ C, orbitMultipartiteEdge (G:=G) E x y → x∈A ∨ y∈B) ∧
      μ A + μ B = μ {x | f x≠x} := by
  classical
  let U := triangleRootSet (G:=G) E m C
  let Bad := {x : Ω | x∈C ∧ m x=x}
  let H := {x : Ω | ∃ y ∈ Bad, PhysicalOrbit (G:=G) x y}
  let T := {x : Ω | ∃ y ∈ U, PhysicalOrbit (G:=G) x y}
  let W := C ∩ (H\T)
  let Z := C\W
  let Q := {x : Ω | ∃ y, PhysicalOrbit (G:=G) x y ∧ m y=y ∧ E.r y x}
  let B := W\Q
  let A := Z ∪ B
  have hBad : MeasurableSet Bad := hC.inter (measurableSet_eq_fun hm.measurable measurable_id)
  have hU : MeasurableSet U := triangleRootSet_borel E m hm.measurable hE C hC hAction
  have hH : MeasurableSet H := triangle_saturation_borel Bad hBad hAction
  have hT : MeasurableSet T := triangle_saturation_borel U hU hAction
  have hW : MeasurableSet W := hC.inter (hH.diff hT)
  have hZ : MeasurableSet Z := hC.diff hW
  have hQ : MeasurableSet Q := by
    have he : Q = ⋃ g : G, {x | m (g • x)=g • x} ∩ {x | E.r (g • x) x} := by
      ext x
      constructor
      · rintro ⟨y,⟨g,rfl⟩,hm,he⟩
        exact mem_iUnion.mpr ⟨g,hm,he⟩
      · intro hx
        obtain ⟨g,hg,hg'⟩ := mem_iUnion.mp hx
        exact ⟨g • x,⟨g,rfl⟩,hg,hg'⟩
    rw [he]
    exact MeasurableSet.iUnion (fun g => (measurableSet_eq_fun (hm.measurable.comp (hAction g)) (hAction g)).inter
      (((hAction g).prodMk measurable_id) hE))
  have hB : MeasurableSet B := hW.diff hQ
  have hA : MeasurableSet A := hZ.union hB
  have cInv {x y : Ω} (h : PhysicalOrbit (G:=G) x y) : y∈C ↔ x∈C := by
    obtain ⟨g,rfl⟩ := h
    exact hInv g x
  have satInv (V : Set Ω) {x y : Ω} (h : PhysicalOrbit (G:=G) x y) :
      (∃ z ∈ V, PhysicalOrbit (G:=G) y z) ↔ (∃ z ∈ V, PhysicalOrbit (G:=G) x z) := by
    exact ⟨fun ⟨z,hz,hy⟩ => ⟨z,hz,physicalOrbit_trans h hy⟩,
      fun ⟨z,hz,hx⟩ => ⟨z,hz,physicalOrbit_trans (physicalOrbit_symm h) hx⟩⟩
  have wInv {x y : Ω} (h : PhysicalOrbit (G:=G) x y) : y∈W ↔ x∈W :=
    and_congr (cInv h) (and_congr (satInv Bad h) (not_congr (satInv U h)))
  have hNotBonus {x : Ω} (hx : x∈W) : x∉U :=
    fun h => hx.2.2 ⟨x,h,physicalOrbit_refl x⟩
  have hAct {x : Ω} (hx : x∈Z) : f x≠x := by
    by_cases hn : m x=x
    · have hHx : x∈H := ⟨x,⟨hx.1,hn⟩,physicalOrbit_refl x⟩
      have ht : x∈T := Classical.byContradiction (fun ht => hx.2 ⟨hx.1,hHx,ht⟩)
      obtain ⟨y,hy,hxy⟩ := ht
      have he := triangle_root_unique_in_orbit E m C hTerm hy (physicalOrbit_symm hxy) hn
      exact (hSuccess x).mpr (Or.inr (he.symm ▸ hy))
    · exact (hSuccess x).mpr (Or.inl hn)
  have hBMove {x : Ω} (hx : x∈B) : m x≠x := fun h =>
    hx.2 ⟨x,physicalOrbit_refl x,h,E.refl x⟩
  have hBtoQ {x : Ω} (hx : x∈B) : m x∈ Q := by
    obtain ⟨a,ha,ho⟩ := hx.1.2.1
    have hxQ : ¬ E.r a x := fun h => hx.2 ⟨a,ho,ha.2,h⟩
    have hAO : PhysicalOrbit (G:=G) a x := physicalOrbit_symm ho
    have hNo : ¬ E.r a (m x) → False := by
      intro h
      obtain ⟨g,hg⟩ := hAO
      have hu : a ∈ U := ⟨ha.1,ha.2,g,hg ▸ hBMove hx,hg ▸ hxQ,hg ▸ h⟩
      exact hx.1.2.2 ⟨a,hu,ho⟩
    exact ⟨a,physicalOrbit_trans (physicalOrbit_symm (hOrb x)) ho,ha.2,Classical.byContradiction hNo⟩
  have hQtoB {x : Ω} (hx : x∈W) (hq : x∈Q) (hmx : m x≠x) : m x∈B := by
    refine ⟨(wInv (hOrb x)).mpr hx,?_⟩
    rintro ⟨b,hob,hb,he⟩
    obtain ⟨a,hoa,ha,he'⟩ := hq
    have hab := (hTerm x hx.1).1 a b hoa (physicalOrbit_trans (hOrb x) hob) ha hb
    exact hLegal x hmx (E.trans (E.symm he') (E.trans hab he))
  have hImage : m '' B = {x | x∈ W ∧ x∈Q ∧ m x≠x} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(wInv (hOrb x)).mpr hx.1,hBtoQ hx,by rw [hi]; exact (hBMove hx).symm⟩
    · intro hz
      exact ⟨m z,hQtoB hz.1 hz.2.1 hz.2.2,hi z⟩
  have hImageM : MeasurableSet (m '' B) := (hm.measurable.measurableEmbedding hi.injective).measurableSet_image.mpr hB
  have hMass : μ (m '' B)=μ B := by
    conv_lhs => rw [← hm.map_eq]
    rw [Measure.map_apply hm.measurable hImageM,hi.injective.preimage_image]
  have hDisj₁ : Disjoint Z B := disjoint_left.mpr fun z hz hb => hz.2 hb.1
  have hDisj₂ : Disjoint (Z ∪ B) (m '' B) := by
    rw [hImage]
    refine disjoint_left.mpr ?_
    rintro x (hx|hx) h
    · exact hx.2 h.1
    · exact hx.2 h.2.1
  have hSet : C ∩ {x | f x≠x} = (Z ∪ B) ∪ (m '' B) := by
    ext x
    rw [hImage]
    constructor
    · rintro ⟨hx,hf'⟩
      by_cases hw : x∈W
      · have hM : m x≠x := ((hSuccess x).mp hf').resolve_right (hNotBonus hw)
        by_cases hq : x∈Q
        · exact Or.inr ⟨hw,hq,hM⟩
        · exact Or.inl (Or.inr ⟨hw,hq⟩)
      · exact Or.inl (Or.inl ⟨hx,hw⟩)
    · rintro ((hz|hb)|h)
      · exact ⟨hz.1,hAct hz⟩
      · exact ⟨hb.1.1,(hSuccess x).mpr (Or.inl (hBMove hb))⟩
      · exact ⟨h.1.1,(hSuccess x).mpr (Or.inl h.2.2)⟩
  have hScore : μ (C ∩ {x | f x ≠ x}) = μ {x | f x≠x} := by
    apply measure_congr
    filter_upwards [hCA] with x hx
    exact propext (and_iff_right hx)
  refine ⟨A,B,hA,hB,?_,?_⟩
  · intro x hx y _ h
    by_cases hw : x∈W
    · by_cases hq : x∈Q
      · refine Or.inr ⟨(wInv h.1).mpr hw,?_⟩
        rintro ⟨b,hob,hb,he⟩
        obtain ⟨a,hoa,ha,he'⟩ := hq
        have hab := (hTerm x hx).1 a b hoa (physicalOrbit_trans h.1 hob) ha hb
        exact h.2 (E.trans (E.symm he') (E.trans hab he))
      · exact Or.inl (Or.inr ⟨hw,hq⟩)
    · exact Or.inl (Or.inl ⟨hx,hw⟩)
  · rw [← hScore,hSet,measure_union hDisj₂ hImageM,hMass]

end CountableMaximalScore
#print axioms countable_odd_cover_certificate


section CountableFirstOptimum
open InvariantsUniversality.Transport.SharpRepair
variable {G Ω : Type*} [Group G] [Countable G] [MulAction G Ω]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]

set_option maxHeartbeats 1800000 in
/-- The first equality of the printed odd correction theorem, on the
countable spatial component, with the actual maximizing order-six
transformation and a precise finite-law strip certificate. -/
theorem countable_odd_order_six_attains_subplan_optimum
    (μ : Measure Ω) [IsFiniteMeasure μ] (x₀ : Ω)
    (E : Setoid Ω) (hE : MeasurableSet {z : Ω × Ω | E.r z.1 z.2})
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ) :
    ∃ (m f : Ω → Ω) (C : Set Ω), MeasurePreserving m μ μ ∧ Involutive m ∧
      MeasurePreserving f μ μ ∧ (∀ x, (f^[6]) x=x) ∧ (∀ x, PhysicalOrbit (G:=G) x (m x)) ∧
      (∀ x, PhysicalOrbit (G:=G) x (f x)) ∧
      MeasurableSet C ∧ (∀ᵐ x ∂μ, x ∈ C) ∧
      μ {x | ¬ E.r x (f x)} = μ {x | ¬ E.r x (m x)} + μ (triangleRootSet (G:=G) E m C) ∧
      (∃ q : Measure (Ω × Ω), q.fst ≤ μ ∧ q.snd ≤ μ ∧
        (∀ᵐ z ∂q, orbitMultipartiteEdge (G:=G) E z.1 z.2) ∧
        q univ = μ {x | ¬ E.r x (f x)}) ∧
      ∀ q : Measure (Ω × Ω), q.fst ≤ μ → q.snd ≤ μ →
        (∀ᵐ z ∂q, orbitMultipartiteEdge (G:=G) E z.1 z.2) → q univ ≤ μ {x | ¬ E.r x (f x)} := by
  obtain ⟨m,hm,hi,hOrb,hLeg,C,hC,hCA,hInv,hTerm⟩ :=
    countable_pmp_terminal_multipartite_matching μ x₀ E hE hAction hPres
  obtain ⟨f,hf,hPow,hfOrb,hfLeg,hSuc⟩ :=
    global_borel_triangle_patch μ E hE hAction hPres m hm.measurable hi hOrb hLeg C hC hTerm
  obtain ⟨A,B,hA,hB,hAB,hCost⟩ :=
    countable_odd_cover_certificate μ E hE hAction m f hm hf.measurable hi hOrb hLeg
      C hC hCA hInv hTerm hSuc
  have hfm (x : Ω) : ¬ E.r x (f x) ↔ f x≠x :=
    ⟨fun h e => h (e.symm ▸ E.refl x),hfLeg x⟩
  have hmm (x : Ω) : ¬ E.r x (m x) ↔ m x≠x :=
    ⟨fun h e => h (e.symm ▸ E.refl x),hLeg x⟩
  have hfEq : {x | ¬ E.r x (f x)} = {x | f x≠x} := Set.ext hfm
  have hmEq : {x | ¬ E.r x (m x)} = {x | m x≠x} := Set.ext hmm
  let U := triangleRootSet (G:=G) E m C
  have hMU : Disjoint {x | m x≠x} U := disjoint_left.mpr fun _ h hu => h hu.2.1
  have hU : MeasurableSet U := triangleRootSet_borel E m hm.measurable hE C hC hAction
  have hunion : {x | f x≠x} = {x | m x≠x} ∪ U := Set.ext hSuc
  refine ⟨m,f,C,hm,hi,hf,hPow,hOrb,hfOrb,hC,hCA,?_,?_,?_⟩
  · rw [hfEq,hmEq,hunion,measure_union hMU hU]
  · let M := {x | f x≠x}
    have hM : MeasurableSet M := (measurableSet_eq_fun hf.measurable measurable_id).compl
    let j (x : Ω) := (x,f x)
    have hj : Measurable j := measurable_id.prodMk hf.measurable
    let q := (μ.restrict M).map j
    have hFst : q.fst ≤ μ := by
      change ((μ.restrict M).map j).map Prod.fst ≤ μ
      rw [Measure.map_map measurable_fst hj]
      have he : Prod.fst ∘ j = id := rfl
      rw [he,Measure.map_id]
      exact Measure.restrict_le_self
    have hSnd : q.snd ≤ μ := by
      change ((μ.restrict M).map j).map Prod.snd ≤ μ
      rw [Measure.map_map measurable_snd hj]
      have he : Prod.snd ∘ j = f := rfl
      rw [he]
      exact (Measure.map_mono (μ:=μ.restrict M) (ν:=μ) Measure.restrict_le_self hf.measurable).trans_eq hf.map_eq
    refine ⟨q,hFst,hSnd,?_,?_⟩
    · apply (ae_map_iff hj.aemeasurable (orbitMultipartiteEdge_borel E hE hAction)).mpr
      filter_upwards [ae_restrict_mem hM] with x hx
      exact ⟨hfOrb x,hfLeg x hx⟩
    · rw [show q=(μ.restrict M).map j from rfl,Measure.map_apply hj MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,hfEq]
  · intro q hX hY hR
    have hX' := ae_of_ae_map measurable_fst.aemeasurable ((Measure.absolutelyContinuous_of_le hX).ae_le hCA)
    have hY' := ae_of_ae_map measurable_snd.aemeasurable ((Measure.absolutelyContinuous_of_le hY).ae_le hCA)
    have hC' : ∀ᵐ z ∂q, z.1 ∈ A ∨ z.2 ∈ B := by
      filter_upwards [hX',hY',hR] with z hx hy hr
      exact hAB z.1 hx z.2 hy hr
    rw [hfEq,← hCost]
    exact strip_cover_bounds_plan q μ μ A B hA hB hX hY hC'

end CountableFirstOptimum
#print axioms countable_odd_order_six_attains_subplan_optimum


section PhysicalOrbitCardinality
open scoped BigOperators
variable {G Ω : Type*} [Group G] [MulAction G Ω]

def FirstOrbitIndex (e : ℕ → G) (x : Ω) (n : ℕ) : Prop :=
  ∀ k<n, e k • x ≠ e n • x

noncomputable def physicalOrbitCount (e : ℕ → G) (x : Ω) : ℝ≥0∞ :=
  ∑' n, if FirstOrbitIndex e x n then 1 else 0

theorem first_index_exists (e : ℕ → G) (he : Surjective e) {x y : Ω}
    (hy : PhysicalOrbit (G:=G) x y) : ∃ n, FirstOrbitIndex e x n ∧ y=e n • x := by
  classical
  have h : ∃ n, y=e n • x := by
    obtain ⟨g,hg⟩ := hy
    obtain ⟨n,rfl⟩ := he g
    exact ⟨n,hg⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  intro k hk hEq
  exact Nat.find_min h hk ((Nat.find_spec h).trans hEq.symm)

theorem first_index_inj (e : ℕ → G) (x : Ω) {n k : ℕ}
    (hn : FirstOrbitIndex e x n) (hk : FirstOrbitIndex e x k)
    (he : e n • x=e k • x) : n=k := by
  rcases lt_trichotomy n k with h|h|h
  · exact False.elim (hk n h he)
  · exact h
  · exact False.elim (hn k h he.symm)

noncomputable def firstOrbitIndexEquiv (e : ℕ → G) (he : Surjective e) (x : Ω) :
    {n : ℕ // FirstOrbitIndex e x n} ≃ {y : Ω // PhysicalOrbit (G:=G) x y} :=
  Equiv.ofBijective (fun n => ⟨e n.1 • x,e n.1,rfl⟩) ⟨
    fun n k hh => Subtype.ext (first_index_inj e x n.2 k.2 (congrArg Subtype.val hh)),
    fun y => by
      obtain ⟨n,hn,hEq⟩ := first_index_exists e he y.2
      exact ⟨⟨n,hn⟩,Subtype.ext hEq.symm⟩⟩

theorem orbitCount_eq_physical_encard (e : ℕ → G) (he : Surjective e) (x : Ω) :
    physicalOrbitCount e x = (({y | PhysicalOrbit (G:=G) x y} : Set Ω).encard : ℝ≥0∞) := by
  classical
  let S := {n : ℕ | FirstOrbitIndex e x n}
  let O := {y : Ω | PhysicalOrbit (G:=G) x y}
  have h : physicalOrbitCount e x=∑' (_ : S), (1:ℝ≥0∞) := by
    have heq := tsum_subtype S (fun _ : ℕ => (1:ℝ≥0∞))
    exact heq.symm
  rw [h,← ENNReal.tsum_set_one O]
  exact (firstOrbitIndexEquiv e he x).tsum_eq (fun _ : O => (1:ℝ≥0∞))

theorem orbitCount_positive (e : ℕ → G) (x : Ω) : 1 ≤ physicalOrbitCount e x := by
  classical
  have h := ENNReal.le_tsum (f := fun n => if FirstOrbitIndex e x n then (1:ℝ≥0∞) else 0) 0
  have h0 : FirstOrbitIndex e x 0 := fun _ hk => (Nat.not_lt_zero _ hk).elim
  simpa only [physicalOrbitCount,ite_eq_left h0] using h

theorem orbitCount_invariant (e : ℕ → G) (he : Surjective e) {x y : Ω}
    (h : PhysicalOrbit (G:=G) x y) : physicalOrbitCount e x=physicalOrbitCount e y := by
  rw [orbitCount_eq_physical_encard e he x,orbitCount_eq_physical_encard e he y]
  have H : {z | PhysicalOrbit (G:=G) x z} = {z | PhysicalOrbit (G:=G) y z} := by
    ext z
    exact ⟨fun h' => physicalOrbit_trans (physicalOrbit_symm h) h',physicalOrbit_trans h⟩
  rw [H]

variable [MeasurableSpace Ω] [StandardBorelSpace Ω]

theorem firstOrbitIndex_borel (e : ℕ → G) (n : ℕ)
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x)) :
    MeasurableSet {x : Ω | FirstOrbitIndex e x n} := by
  have he : {x : Ω | FirstOrbitIndex e x n} =
      ⋂ k : Fin n, {x : Ω | e k.1 • x = e n • x}ᶜ := by
    ext x
    simp only [Set.mem_iInter,Set.mem_compl_iff,Set.mem_ofPred_eq]
    exact ⟨fun h k => h k.1 k.2,fun h k hk => h ⟨k,hk⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun k => (measurableSet_eq_fun (hAction (e k.1)) (hAction (e n))).compl

theorem physicalOrbitCount_measurable (e : ℕ → G)
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x)) : Measurable (physicalOrbitCount (Ω:=Ω) e) := by
  classical
  have h : physicalOrbitCount e = ∑' n, ({x : Ω | FirstOrbitIndex e x n}).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext x
    rw [Pi.tsum_apply (Pi.summable.2 (fun _ => ENNReal.summable))]
    rfl
  have hm (n : ℕ) : Measurable (({x : Ω | FirstOrbitIndex e x n}).indicator (fun _ => (1:ℝ≥0∞))) :=
    (measurable_const (a:=(1:ℝ≥0∞))).indicator (firstOrbitIndex_borel e n hAction)
  have he : (∑' n, ({x : Ω | FirstOrbitIndex e x n}).indicator (fun _ => (1:ℝ≥0∞))) =
      fun x => ∑' n, ({x : Ω | FirstOrbitIndex e x n}).indicator (fun _ => (1:ℝ≥0∞)) x :=
    funext (fun x => Pi.tsum_apply (Pi.summable.2 (fun _ => ENNReal.summable)))
  rw [h,he]
  exact Measurable.tsum hm

end PhysicalOrbitCardinality
#print axioms orbitCount_eq_physical_encard
#print axioms physicalOrbitCount_measurable


section OrbitTransversalIntegral
open scoped BigOperators
variable {G Ω : Type*} [Group G] [MulAction G Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- Counting the distinct first-translator images of a Borel transversal
converts the mass of its saturation into a fiber-count weighted
integral. This uses the actual orbit cardinal, even on infinite orbits. -/
theorem physical_orbit_transversal_weighted (μ : Measure Ω)
    (e : ℕ → G) (he : Surjective e)
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ)
    (U : Set Ω) (hU : MeasurableSet U)
    (hUnique : ∀ x ∈ U, ∀ y ∈ U, PhysicalOrbit (G:=G) x y → x=y)
    (w : Ω → ℝ≥0∞) (hw : Measurable w)
    (hW : ∀ {x y}, PhysicalOrbit (G:=G) x y → w y=w x) :
    (∫⁻ x in {x | ∃ y ∈ U, PhysicalOrbit (G:=G) x y}, w x ∂μ) =
      ∫⁻ x in U, physicalOrbitCount e x * w x ∂μ := by
  classical
  let F (n : ℕ) := {x : Ω | FirstOrbitIndex e x n}
  let D (n : ℕ) := F n ∩ U
  let p (n : ℕ) (x : Ω) := e n • x
  let V (n : ℕ) := p n '' D n
  have hF (n : ℕ) : MeasurableSet (F n) := firstOrbitIndex_borel e n hAction
  have hD (n : ℕ) : MeasurableSet (D n) := (hF n).inter hU
  have hPE (n : ℕ) : MeasurableEmbedding (p n) := (hAction (e n)).measurableEmbedding (smul_injective_actual (e n))
  have hV (n : ℕ) : MeasurableSet (V n) := (hPE n).measurableSet_image.mpr (hD n)
  have hVDs : Pairwise (Disjoint on V) := by
    intro n k hnk
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hEq⟩
    have hxy : PhysicalOrbit (G:=G) x y := physicalOrbit_trans
      ⟨e n,rfl⟩ (physicalOrbit_symm ⟨e k,hEq.symm⟩)
    have h := hUnique x hx.2 y hy.2 hxy
    subst y
    exact hnk (first_index_inj e x hx.1 hy.1 hEq.symm)
  have hAll : (⋃ n, V n) = {x | ∃ y ∈ U, PhysicalOrbit (G:=G) x y} := by
    ext x
    constructor
    · intro h
      obtain ⟨n,y,hy,rfl⟩ := mem_iUnion.mp h
      exact ⟨y,hy.2,physicalOrbit_symm ⟨e n,rfl⟩⟩
    · rintro ⟨y,hy,h⟩
      obtain ⟨n,hn,heq⟩ := first_index_exists e he (physicalOrbit_symm h)
      exact mem_iUnion.mpr ⟨n,y,⟨hn,hy⟩,heq.symm⟩
  have hMap (n : ℕ) : (μ.restrict (D n)).map (p n)=μ.restrict (V n) := by
    conv_rhs => rw [← hPres (e n)]
    rw [Measure.restrict_map (hPE n).measurable (hV n)]
    change _ = (μ.restrict (p n ⁻¹' (p n '' D n))).map (p n)
    rw [(hPE n).injective.preimage_image]
  have hTerm (n : ℕ) :
      (∫⁻ x in V n, w x ∂μ) = ∫⁻ x in U, (F n).indicator w x ∂μ := by
    rw [← hMap n,lintegral_map hw (hPE n).measurable,lintegral_indicator (hF n),
      Measure.restrict_restrict (hF n)]
    exact lintegral_congr (fun x => hW (show PhysicalOrbit (G:=G) x (p n x) from ⟨e n,rfl⟩))
  rw [← hAll,Measure.restrict_iUnion hVDs hV,lintegral_sum_measure]
  simp_rw [hTerm]
  rw [← lintegral_tsum (fun n => (hw.indicator (hF n)).aemeasurable)]
  apply lintegral_congr
  intro x
  unfold physicalOrbitCount
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro n
  by_cases h : FirstOrbitIndex e x n
  · rw [indicator_of_mem (show x ∈ F n from h),ite_eq_left h,one_mul]
  · rw [indicator_of_notMem (show x ∉ F n from h),ite_eq_right h,zero_mul]

theorem physical_orbit_transversal_counting (μ : Measure Ω) [IsFiniteMeasure μ]
    (e : ℕ → G) (he : Surjective e)
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ)
    (U : Set Ω) (hU : MeasurableSet U)
    (hUnique : ∀ x ∈ U, ∀ y ∈ U, PhysicalOrbit (G:=G) x y → x=y) :
    μ (U ∩ {x | physicalOrbitCount e x = ⊤})=0 ∧
      μ U = ∫⁻ x in {x | ∃ y ∈ U, PhysicalOrbit (G:=G) x y},
        (physicalOrbitCount e x)⁻¹ ∂μ := by
  let b := physicalOrbitCount (Ω:=Ω) e
  let Inf := {x | b x = ⊤}
  have hB : Measurable b := physicalOrbitCount_measurable e hAction
  have hInf : MeasurableSet Inf := hB (measurableSet_singleton _)
  have h := physical_orbit_transversal_weighted μ e he hAction hPres U hU hUnique
    (fun _ => 1) measurable_const (fun _ => rfl)
  have hFin : (∫⁻ x in U, b x ∂μ) ≠ ⊤ := by
    simp only [mul_one,lintegral_const,one_mul] at h
    rw [← h,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact measure_ne_top _ _
  have hZero : μ (U ∩ Inf)=0 := by
    by_contra hn
    have hi : (∫⁻ x in U, Inf.indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂μ) = ⊤ := by
      rw [lintegral_indicator hInf,lintegral_const,Measure.restrict_restrict hInf,
        Measure.restrict_apply MeasurableSet.univ,univ_inter,inter_comm,
        ENNReal.top_mul hn]
    have hl : (∫⁻ x in U, Inf.indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂μ) ≤
        (∫⁻ x in U, b x ∂μ) := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Inf
      · rw [indicator_of_mem hx,show b x=⊤ from hx]
      · rw [indicator_of_notMem hx]
        exact bot_le
    exact hFin (top_unique (hi ▸ hl))
  have hNull : ∀ᵐ x ∂(μ.restrict U), b x ≠ ⊤ := by
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.restrict_apply hInf,inter_comm]
    exact hZero
  refine ⟨hZero,?_⟩
  rw [physical_orbit_transversal_weighted μ e he hAction hPres U hU hUnique
    (fun x => (b x)⁻¹) ((continuous_inv : Continuous fun x : ℝ≥0∞ => x⁻¹).measurable.comp hB)
    (fun hh => congrArg Inv.inv (orbitCount_invariant e he hh).symm)]
  have heq : (∫⁻ x in U, b x*(b x)⁻¹ ∂μ) = ∫⁻ _ in U, (1:ℝ≥0∞) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hNull] with x hx
    exact ENNReal.mul_inv_cancel (ne_of_gt ((zero_lt_one' ℝ≥0∞).trans_le (orbitCount_positive e x))) hx
  rw [show (fun x : Ω => physicalOrbitCount e x * (b x)⁻¹) = (fun x => b x*(b x)⁻¹) from rfl,
    heq,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]

end OrbitTransversalIntegral
#print axioms physical_orbit_transversal_counting


section ExactRootMass
variable {G Ω : Type*} [Group G] [MulAction G Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- A Borel set hitting every finite orbit of an actual partial transversal
carries that transversal's mass. One representative per infinite orbit
is automatically null, so there is no infinite-orbit choice premise. -/
theorem finite_orbit_hitting_dominates_transversal (μ : Measure Ω) [IsFiniteMeasure μ]
    (e : ℕ → G) (he : Surjective e)
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ)
    (U A : Set Ω) (hU : MeasurableSet U) (hA : MeasurableSet A)
    (hUnique : ∀ x ∈ U, ∀ y ∈ U, PhysicalOrbit (G:=G) x y → x=y)
    (hHit : ∀ x ∈ U, physicalOrbitCount e x ≠ ⊤ → ∃ y ∈ A, PhysicalOrbit (G:=G) x y) :
    ∃ V : Set Ω, MeasurableSet V ∧ V ⊆ A ∩ {x | ∃ y ∈ U, PhysicalOrbit (G:=G) x y} ∧
      μ V = μ U := by
  classical
  let Inf := {x : Ω | physicalOrbitCount e x=⊤}
  have hInf : MeasurableSet Inf := physicalOrbitCount_measurable e hAction (measurableSet_singleton _)
  let F := U\Inf
  have hF : MeasurableSet F := hU.diff hInf
  have hFUnique : ∀ x ∈ F, ∀ y ∈ F, PhysicalOrbit (G:=G) x y → x=y :=
    fun x hx y hy h => hUnique x hx.1 y hy.1 h
  obtain ⟨hZ,_⟩ := physical_orbit_transversal_counting μ e he hAction hPres U hU hUnique
  have hFU : μ F=μ U := by
    have hEq : F ∪ (U∩Inf) = U := by ext x; simp only [F,mem_union,mem_sdiff,mem_inter_iff]; tauto
    have hDisj : Disjoint F (U∩Inf) := disjoint_left.mpr fun _ hx hy => hx.2 hy.2
    calc
      _ = μ F + μ (U∩Inf) := by rw [hZ,add_zero]
      _ = μ (F ∪ (U∩Inf)) := (measure_union hDisj (hU.inter hInf)).symm
      _ = _ := congrArg μ hEq
  let read (n : ℕ) (x : Ω) := e n • x
  let D (n : ℕ) := read n ⁻¹' A
  have hD (n : ℕ) : MeasurableSet (D n) := hAction (e n) hA
  obtain ⟨t,ht,hPick,_⟩ := exists_countable_borel_reading D hD read (fun n => hAction (e n)) id measurable_id
  have hTap {x : Ω} (hx : x∈F) : t x ∈ A ∧ PhysicalOrbit (G:=G) x (t x) := by
    have hCover : x ∈ ⋃ n, D n := by
      obtain ⟨y,hy,g,rfl⟩ := hHit x hx.1 hx.2
      obtain ⟨n,rfl⟩ := he g
      exact mem_iUnion.mpr ⟨n,hy⟩
    obtain ⟨n,hn,h⟩ := hPick x hCover
    exact ⟨h.symm ▸ hn,e n,h⟩
  have hInj : Set.InjOn t F := by
    intro x hx y hy he
    exact hFUnique x hx y hy (physicalOrbit_trans (hTap hx).2 (he.symm ▸ physicalOrbit_symm (hTap hy).2))
  let V := t '' F
  let _ : StandardBorelSpace F := hF.standardBorel
  let tF (x : F) : Ω := t x.1
  have htF : MeasurableEmbedding tF := (ht.comp measurable_subtype_coe).measurableEmbedding
    (fun x y h => Subtype.ext (hInj x.2 y.2 h))
  have hRange : V = range tF := by
    ext x
    exact ⟨fun ⟨y,hy,hh⟩ => ⟨⟨y,hy⟩,hh⟩,fun ⟨y,hh⟩ => ⟨y.1,y.2,hh⟩⟩
  have hV : MeasurableSet V := hRange.symm ▸ htF.measurableSet_range
  have hVUnique : ∀ x ∈ V, ∀ y ∈ V, PhysicalOrbit (G:=G) x y → x=y := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hz
    exact congrArg t (hFUnique x hx y hy
      (physicalOrbit_trans (hTap hx).2 (physicalOrbit_trans hz (physicalOrbit_symm (hTap hy).2))))
  have hSat : {x | ∃ y ∈ V, PhysicalOrbit (G:=G) x y} =
      {x | ∃ y ∈ F, PhysicalOrbit (G:=G) x y} := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,hz⟩
      exact ⟨y,hy,physicalOrbit_trans hz (physicalOrbit_symm (hTap hy).2)⟩
    · rintro ⟨y,hy,hz⟩
      exact ⟨t y,⟨y,hy,rfl⟩,physicalOrbit_trans hz (hTap hy).2⟩
  have hMass : μ V=μ F := by
    rw [(physical_orbit_transversal_counting μ e he hAction hPres V hV hVUnique).2,hSat]
    exact (physical_orbit_transversal_counting μ e he hAction hPres F hF hFUnique).2.symm
  refine ⟨V,hV,?_,hMass.trans hFU⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(hTap hx).1,⟨x,hx.1,physicalOrbit_symm (hTap hx).2⟩⟩

end ExactRootMass
#print axioms finite_orbit_hitting_dominates_transversal


section FiniteCompetingInvolution
variable {G Ω : Type*} [Group G] [MulAction G Ω]

section FiniteCard
variable [Fintype Ω]
noncomputable def fixedPartnerFinset (m : Ω → Ω) : Finset Ω :=
  Finset.univ.filter (fun z => m z=z)

theorem finite_involution_card_eq (m : Ω → Ω) (hm : Involutive m) :
    ∃ k : ℕ, Fintype.card Ω = 2*k + (fixedPartnerFinset m).card := by
  classical
  let order := Fintype.equivFin Ω
  let P := Finset.univ.filter (fun z => order z < order (m z))
  let Q := Finset.univ.filter (fun z => order (m z) < order z)
  let F := Finset.univ.filter (fun z => m z=z)
  have hPQ : P.card=Q.card := by
    apply le_antisymm
    · apply Finset.card_le_card_of_injOn m _ hm.injective.injOn
      intro x hx
      have h : order x < order (m x) := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [hm x] using h⟩
    · apply Finset.card_le_card_of_injOn m _ hm.injective.injOn
      intro x hx
      have h : order (m x) < order x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [hm x] using h⟩
  have hd₁ : Disjoint P Q := Finset.disjoint_left.mpr (fun _ h₁ h₂ =>
    (lt_asymm (Finset.mem_filter.mp h₁).2) (Finset.mem_filter.mp h₂).2)
  have hd₂ : Disjoint (P ∪ Q) F := by
    apply Finset.disjoint_left.mpr
    intro x h hF
    have hx : m x=x := (Finset.mem_filter.mp hF).2
    rcases Finset.mem_union.mp h with h|h
    · exact (lt_irrefl (order x)) (by simpa only [hx] using (Finset.mem_filter.mp h).2)
    · exact (lt_irrefl (order x)) (by simpa only [hx] using (Finset.mem_filter.mp h).2)
  have hall : P ∪ Q ∪ F = Finset.univ := by
    ext x
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true,P,Q,F]
    rcases lt_trichotomy (order x) (order (m x)) with hl|he|hg
    · exact Or.inl (Or.inl hl)
    · exact Or.inr (order.injective he.symm)
    · exact Or.inl (Or.inr hg)
  have h := congrArg Finset.card hall
  rw [Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁,hPQ,Finset.card_univ] at h
  refine ⟨Q.card,?_⟩
  change Fintype.card Ω=2*Q.card+F.card
  omega

end FiniteCard

/-- A single fixed point of the terminal pairing of a finite physical
orbit forces every alternative involution on the same orbit to have a
fixed point. No return-time regularity is assumed. -/
theorem finite_unique_root_forces_competing_fixed (e : ℕ → G) (he : Surjective e)
    (m t : Ω → Ω) (hm : Involutive m) (ht : Involutive t)
    (hMO : ∀ z, PhysicalOrbit (G:=G) z (m z)) (hTO : ∀ z, PhysicalOrbit (G:=G) z (t z))
    (x : Ω) (hFinite : physicalOrbitCount e x ≠ ⊤)
    (hRoot : ∀ y, PhysicalOrbit (G:=G) x y → (m y=y ↔ y=x)) :
    ∃ y, PhysicalOrbit (G:=G) x y ∧ t y=y := by
  classical
  let O := {y | PhysicalOrbit (G:=G) x y}
  have hO : O.Finite := encard_ne_top_iff.mp (fun h => hFinite (by
    rw [orbitCount_eq_physical_encard e he x,show ({y | PhysicalOrbit (G:=G) x y} : Set Ω).encard = ⊤ from h]
    exact ENat.toENNReal_top))
  let _ := hO.fintype
  let m' (z : O) := (⟨m z.1,physicalOrbit_trans z.2 (hMO z.1)⟩ : O)
  let t' (z : O) := (⟨t z.1,physicalOrbit_trans z.2 (hTO z.1)⟩ : O)
  have hm' : Involutive m' := fun z => Subtype.ext (hm z.1)
  have ht' : Involutive t' := fun z => Subtype.ext (ht z.1)
  let x' : O := ⟨x,physicalOrbit_refl x⟩
  have hFix : fixedPartnerFinset m' = {x'} := by
    ext z
    simp only [fixedPartnerFinset,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => Subtype.ext ((hRoot z.1 z.2).mp (congrArg Subtype.val h)),
      fun h => Subtype.ext ((hRoot z.1 z.2).mpr (congrArg Subtype.val h))⟩
  obtain ⟨k,hOdd⟩ := finite_involution_card_eq m' hm'
  rw [hFix,Finset.card_singleton] at hOdd
  by_contra! H
  obtain ⟨j,hEven⟩ := finite_involution_card_eq t' ht'
  have hEmpty : fixedPartnerFinset t' = ∅ := by
    ext z
    simp only [fixedPartnerFinset,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact fun h => H z.1 z.2 (congrArg Subtype.val h)
  rw [hEmpty,Finset.card_empty,hOdd] at hEven
  omega

end FiniteCompetingInvolution
#print axioms finite_unique_root_forces_competing_fixed


section CountableInvolutionUpper
variable {G Ω : Type*} [Group G] [Countable G] [MulAction G Ω]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]

theorem pmp_map_violation_le_strip_cost
    (μ : Measure Ω) (E : Setoid Ω)
    (C A B : Set Ω) (_hC : MeasurableSet C) (hCA : ∀ᵐ x ∂μ, x∈C)
    (hB : MeasurableSet B)
    (hCover : ∀ x ∈ C, ∀ y ∈ C, orbitMultipartiteEdge (G:=G) E x y → x∈A ∨ y∈B)
    (g : Ω → Ω) (hg : MeasurePreserving g μ μ) (hOrb : ∀ x, PhysicalOrbit (G:=G) x (g x)) :
    μ {x | ¬ E.r x (g x)} ≤ μ A + μ B := by
  have hGC : ∀ᵐ x ∂μ, g x∈C := by
    apply ae_of_ae_map hg.measurable.aemeasurable
    rwa [hg.map_eq]
  have hAE : ∀ᵐ x ∂μ, x ∈ {x | ¬ E.r x (g x)} → x ∈ A ∪ g ⁻¹' B := by
    filter_upwards [hCA,hGC] with x hx hy h
    exact hCover x hx (g x) hy ⟨hOrb x,h⟩
  calc
    _ ≤ μ (A ∪ g ⁻¹' B) := measure_mono_ae hAE
    _ ≤ μ A + μ (g ⁻¹' B) := measure_union_le _ _
    _ = _ := by rw [← Measure.map_apply hg.measurable hB,hg.map_eq]

set_option maxHeartbeats 3000000 in
theorem countable_borel_involution_no_better_than_terminal
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Setoid Ω)
    (hE : MeasurableSet {z : Ω × Ω | E.r z.1 z.2})
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ)
    (m f : Ω → Ω) (hm : MeasurePreserving m μ μ) (hf : MeasurePreserving f μ μ)
    (hI : Involutive m) (hPow : ∀ x, (f^[6]) x=x)
    (hMOrb : ∀ x, PhysicalOrbit (G:=G) x (m x)) (hFOrb : ∀ x, PhysicalOrbit (G:=G) x (f x))
    (hMLeg : ∀ x, m x≠x → ¬ E.r x (m x)) (hFLeg : ∀ x, f x≠x → ¬ E.r x (f x))
    (C : Set Ω) (hC : MeasurableSet C) (hCA : ∀ᵐ x ∂μ, x∈C)
    (hInv : ∀ (g : G) (x : Ω), g • x ∈ C ↔ x ∈ C)
    (hTerm : ∀ a ∈ C,
      (∀ x y, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
        m x=x → m y=y → E.r x y) ∧
      (∀ x y u, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
        PhysicalOrbit (G:=G) a u → x≠y → m x=x → m y=y → m u≠u →
        ¬ E.r x u → ¬ E.r (m u) y → False))
    (hSuc : ∀ x, f x≠x ↔ m x≠x ∨ x ∈ triangleRootSet (G:=G) E m C) :
    ∀ t : Ω → Ω, MeasurePreserving t μ μ → Involutive t →
      (∀ x, PhysicalOrbit (G:=G) x (t x)) → μ {x | ¬ E.r x (t x)} ≤ μ {x | ¬ E.r x (m x)} := by
  classical
  intro t ht hTI hTOrb
  let U := triangleRootSet (G:=G) E m C
  let S := {x | ∃ y ∈ U, PhysicalOrbit (G:=G) x y}
  have hU : MeasurableSet U := triangleRootSet_borel E m hm.measurable hE C hC hAction
  have hS : MeasurableSet S := triangle_saturation_borel U hU hAction
  have hSInv {x y : Ω} (h : PhysicalOrbit (G:=G) x y) : y∈S ↔ x∈S := by
    exact ⟨fun ⟨z,hz,hy⟩ => ⟨z,hz,physicalOrbit_trans h hy⟩,
      fun ⟨z,hz,hx⟩ => ⟨z,hz,physicalOrbit_trans (physicalOrbit_symm h) hx⟩⟩
  have hLose {x : Ω} (hx : x ∈ S) : ¬ E.r x (f x) := by
    apply hFLeg x
    by_cases hv : m x=x
    · obtain ⟨y,hy,hxy⟩ := hx
      have he := triangle_root_unique_in_orbit E m C hTerm hy (physicalOrbit_symm hxy) hv
      exact (hSuc x).mpr (Or.inr (he.symm ▸ hy))
    · exact (hSuc x).mpr (Or.inl hv)
  have hUnique (x : Ω) (hx : x∈U) (y : Ω) (hy : y∈U) (h : PhysicalOrbit (G:=G) x y) : x=y :=
    (triangle_root_unique_in_orbit E m C hTerm hx h hy.2.1).symm
  obtain ⟨e,he⟩ := exists_surjective_nat G
  obtain ⟨V,hV,hVS,hMass⟩ := finite_orbit_hitting_dominates_transversal μ e he hAction hPres U
    {x | t x=x} hU (measurableSet_eq_fun ht.measurable measurable_id) hUnique
    (fun x hx hh => by
      obtain ⟨y,hy,hTy⟩ := finite_unique_root_forces_competing_fixed e he m t hI hTI hMOrb hTOrb x hh
        (fun y hy => ⟨triangle_root_unique_in_orbit E m C hTerm hx hy,fun h => h.symm ▸ hx.2.1⟩)
      exact ⟨y,hTy,hy⟩)
  let D := {x | ¬ E.r x (t x)}
  have hD : MeasurableSet D := ((measurable_id.prodMk ht.measurable) hE).compl
  have hDisjV : Disjoint (D ∩ S) V := disjoint_left.mpr fun x hx hv =>
    hx.1 ((hVS hv).1.symm ▸ E.refl x)
  have hInside : μ (D ∩ S) + μ U ≤ μ S := by
    rw [← hMass,← measure_union hDisjV hV]
    exact measure_mono (union_subset inter_subset_right (fun _ hv => (hVS hv).2))
  let g (x : Ω) := if x∈S then f x else t x
  have hg : Measurable g := hf.measurable.ite hS ht.measurable
  have hFunc (x : Ω) : PhysicalOrbit (G:=G) x (g x) := by
    by_cases hx : x∈S
    · exact (show g x=f x from ite_eq_left hx).symm ▸ hFOrb x
    · exact (show g x=t x from ite_eq_right hx).symm ▸ hTOrb x
  have hFbij : Bijective f := by
    refine ⟨LeftInverse.injective (g:=f^[5]) hPow,?_⟩
    apply RightInverse.surjective (g:=f^[5])
    intro x
    exact (Function.iterate_succ_apply' f 5 x).symm.trans (hPow x)
  have hGbij : Bijective g := by
    constructor
    · intro x y hh
      have he' : g x∈S ↔ g y∈S := by rw [hh]
      have he : x∈S ↔ y∈S := (hSInv (hFunc x)).symm.trans (he'.trans (hSInv (hFunc y)))
      by_cases hx : x∈S
      · apply hFbij.1
        simpa only [g,ite_eq_left hx,ite_eq_left (he.mp hx)] using hh
      · apply hTI.injective
        simpa only [g,ite_eq_right hx,ite_eq_right (fun hy => hx (he.mpr hy))] using hh
    · intro y
      by_cases hy : y∈S
      · obtain ⟨x,hx⟩ := hFbij.2 y
        have hx' : x∈S := (hSInv (hFOrb x)).mp (hx.symm ▸ hy)
        exact ⟨x,(show g x=f x from ite_eq_left hx').trans hx⟩
      · let x := t y
        have hx : x∉S := fun h => hy ((hSInv (hTOrb y)).mp h)
        exact ⟨x,(show g x=t x from ite_eq_right hx).trans (hTI y)⟩
  have hgP := countable_orbit_borel_bijection_preserves μ hAction hPres g hg hGbij hFunc
  have hSet : {x | ¬ E.r x (g x)}= S ∪ (D\S) := by
    ext x
    by_cases hx : x∈S
    · simp only [g,Set.mem_ofPred_eq,mem_union,mem_sdiff,hx,true_or]
      exact iff_true_intro (hLose hx)
    · simp [g,hx,D]
  have hShift : μ D + μ U ≤ μ {x | ¬ E.r x (g x)} := by
    rw [hSet,measure_union (Set.disjoint_left.mpr (fun x hx hy => hy.2 hx)) (hD.diff hS),
      ← measure_inter_add_sdiff D hS]
    calc
      _ = (μ (D ∩ S)+μ U)+μ (D\S) := by ac_rfl
      _ ≤ _ := add_le_add_left hInside _
  obtain ⟨A,B,hA,hB,hCover,hCost⟩ :=
    countable_odd_cover_certificate μ E hE hAction m f hm hf.measurable hI hMOrb hMLeg
      C hC hCA hInv hTerm hSuc
  have hc := pmp_map_violation_le_strip_cost μ E C A B hC hCA hB hCover g hgP hFunc
  have hmEq : {x | ¬ E.r x (m x)} = {x | m x≠x} :=
    Set.ext (fun x => ⟨fun h e => h (e.symm ▸ E.refl x),hMLeg x⟩)
  have heq : {x | f x≠x} = {x | m x≠x} ∪ U := Set.ext hSuc
  have hDisj : Disjoint {x | m x≠x} U := disjoint_left.mpr fun _ hx hu => hx hu.2.1
  rw [hCost,heq,measure_union hDisj hU,← hmEq] at hc
  exact (ENNReal.add_le_add_iff_right (measure_ne_top μ U)).mp (hShift.trans hc)

end CountableInvolutionUpper
#print axioms countable_borel_involution_no_better_than_terminal


section BalancedClassInterface
variable {Ω : Type*} (E : Setoid Ω)
structure TerminalPairing where
  mate : Ω → Ω
  involution : Involutive mate
  legal : ∀ x, mate x ≠ x → ¬ E.r x (mate x)
  noOne : ∀ x y, mate x=x → mate y=y → E.r x y
  noThree : ∀ x y u, x≠y → mate x=x → mate y=y → mate u≠u →
    ¬ E.r x u → ¬ E.r (mate u) y → False

namespace TerminalPairing
variable {E} (M : TerminalPairing E)

def NeedsTriangle (x : Ω) : Prop :=
  M.mate x=x ∧ ∃ u, M.mate u≠u ∧ ¬ E.r x u ∧ ¬ E.r x (M.mate u)

theorem unique_free_of_triangle {x y : Ω} (h : M.NeedsTriangle x) (hy : M.mate y=y) : x=y := by
  by_contra hn
  obtain ⟨hx,u,hu,hxu,hxv⟩ := h
  have hxy := M.noOne x y hx hy
  exact M.noThree x y u hn hx hy hu hxu (fun hvy => hxv (E.trans hxy (E.symm hvy)))

theorem complement_mate_to_free_part {x : Ω} (hx : M.mate x=x) (ht : ¬ M.NeedsTriangle x)
    {y : Ω} (hy : ¬ E.r x y) : E.r x (M.mate y) ∧ M.mate y≠y := by
  have hm : M.mate y≠y := fun he => hy (M.noOne x y hx he)
  exact ⟨Classical.byContradiction (fun hn => ht ⟨hx,y,hm,hy,hn⟩),hm⟩

def complement_bijects_matched_free_part {x : Ω} (hx : M.mate x=x)
    (ht : ¬ M.NeedsTriangle x) :
    {y : Ω // ¬ E.r x y} ≃ {y : Ω // E.r x y ∧ M.mate y≠y} := by
  refine ⟨fun y => ⟨M.mate y.1,by
      simpa only [M.involution y.1,ne_comm] using M.complement_mate_to_free_part hx ht y.2⟩,
    fun y => ⟨M.mate y.1,fun ha => (M.legal y.1 y.2.2) (E.trans (E.symm y.2.1) ha)⟩,?_ ,?_⟩
  · intro y; exact Subtype.ext (M.involution y.1)
  · intro y; exact Subtype.ext (M.involution y.1)
end TerminalPairing


section FiniteLocal
variable [Fintype Ω]
namespace TerminalPairing
variable {E : Setoid Ω} (M : TerminalPairing E)

noncomputable def part (_M : TerminalPairing E) (z : Ω) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun x => E.r z x)

theorem mem_part (z x : Ω) : x ∈ M.part z ↔ E.r z x := by
  classical
  simp [part]

theorem triangle_implies_odd_balanced {x : Ω} (ht : M.NeedsTriangle x) :
    ∃ k : ℕ, Fintype.card Ω=2*k+1 ∧ ∀ y, (M.part y).card≤k := by
  classical
  obtain ⟨hx,u,hu,hxu,hxv⟩ := ht
  have fix : fixedPartnerFinset M.mate = {x} := by
    ext z
    simp only [fixedPartnerFinset,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun hz => (M.unique_free_of_triangle ⟨hx,u,hu,hxu,hxv⟩ hz).symm,
      fun hz => hz.symm ▸ hx⟩
  obtain ⟨k,hk⟩ := finite_involution_card_eq M.mate M.involution
  rw [fix,Finset.card_singleton] at hk
  refine ⟨k,hk,fun y => ?_⟩
  let P := M.part y
  have Pcomp : Pᶜ.card=Fintype.card Ω-P.card := Finset.card_compl P
  have hPC : P.card≤Fintype.card Ω := P.card_le_univ
  by_cases hy : x ∈ P
  · have hyx : E.r y x := (M.mem_part y x).mp hy
    have huP : u ∈ Pᶜ := Finset.mem_compl.mpr fun h =>
      hxu (E.trans (E.symm hyx) ((M.mem_part y u).mp h))
    have hvP : M.mate u ∉ P := fun h =>
      hxv (E.trans (E.symm hyx) ((M.mem_part y (M.mate u)).mp h))
    have hc : (P.erase x).card≤(Pᶜ.erase u).card := by
      apply Finset.card_le_card_of_injOn M.mate _ M.involution.injective.injOn
      intro z hz
      have hs := Finset.mem_erase.mp hz
      have hneq : M.mate z≠z := fun h => hs.1 (M.unique_free_of_triangle ⟨hx,u,hu,hxu,hxv⟩ h).symm
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_compl.mpr ?_⟩
      · intro he
        exact hvP ((M.involution.injective (he.trans (M.involution u).symm)) ▸ hs.2)
      · exact fun ht => M.legal z hneq
          (E.trans (E.symm ((M.mem_part y z).mp hs.2)) ((M.mem_part y (M.mate z)).mp ht))
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem huP,Pcomp,hk] at hc
    have hzero : 0<P.card := Finset.card_pos.mpr ⟨x,hy⟩
    have hone : 0<Pᶜ.card := Finset.card_pos.mpr ⟨u,huP⟩
    rw [Pcomp,hk] at hone
    change P.card≤k
    omega
  · have hxc : x ∈ Pᶜ := Finset.mem_compl.mpr hy
    have hc : P.card≤(Pᶜ.erase x).card := by
      apply Finset.card_le_card_of_injOn M.mate _ M.involution.injective.injOn
      intro z hz
      have hneq : M.mate z≠z := fun he => hy ((M.unique_free_of_triangle ⟨hx,u,hu,hxu,hxv⟩ he).symm ▸ hz)
      apply Finset.mem_erase.mpr
      refine ⟨fun he => hy ((M.involution.injective (he.trans hx.symm)) ▸ hz),Finset.mem_compl.mpr ?_⟩
      exact fun ht => M.legal z hneq
        (E.trans (E.symm ((M.mem_part y z).mp hz)) ((M.mem_part y (M.mate z)).mp ht))
    rw [Finset.card_erase_of_mem hxc,Pcomp,hk] at hc
    change P.card≤k
    omega

theorem odd_balanced_implies_triangle (k : ℕ) (hk : Fintype.card Ω=2*k+1)
    (hb : ∀ y, (M.part y).card≤k) : ∃ x, M.NeedsTriangle x := by
  classical
  have hEx : ∃ x, M.mate x=x := by
    by_contra! H
    obtain ⟨n,hn⟩ := finite_involution_card_eq M.mate M.involution
    have hz : fixedPartnerFinset M.mate = ∅ := by ext x; simp [fixedPartnerFinset,H x]
    rw [hz,Finset.card_empty,hk] at hn
    omega
  obtain ⟨x,hx⟩ := hEx
  refine ⟨x,Classical.byContradiction ?_⟩
  intro hu
  let P := M.part x
  have hP : P.card≤k := hb x
  have hc : Pᶜ.card≤(P.erase x).card := by
    apply Finset.card_le_card_of_injOn M.mate _ M.involution.injective.injOn
    intro z hz
    have h := M.complement_mate_to_free_part hx hu (fun hz' =>
      (Finset.mem_compl.mp hz) ((M.mem_part x z).mpr hz'))
    refine Finset.mem_erase.mpr ⟨?_,(M.mem_part x _).mpr h.1⟩
    exact fun he => h.2 (M.involution.injective (he.trans hx.symm) ▸ hx)
  have hm : x ∈ P := (M.mem_part x x).mpr (E.refl x)
  rw [Finset.card_erase_of_mem hm,Finset.card_compl,hk] at hc
  omega

theorem triangle_iff_odd_balanced :
    (∃ x, M.NeedsTriangle x) ↔ (∃ k : ℕ, Fintype.card Ω=2*k+1 ∧ ∀ y, (M.part y).card≤k) := by
  constructor
  · rintro ⟨x,hx⟩
    exact M.triangle_implies_odd_balanced hx
  · rintro ⟨k,hk,hb⟩
    exact M.odd_balanced_implies_triangle k hk hb

end TerminalPairing
end FiniteLocal
end BalancedClassInterface

section ActualOddBalancedOrbits
variable {G Ω : Type*} [Group G] [MulAction G Ω]

def physicalOddBalancedOrbit (E : Setoid Ω) (a : Ω) : Prop :=
  ∃ k : ℕ, ({x | PhysicalOrbit (G:=G) a x} : Set Ω).encard = (2*k+1 : ℕ) ∧
    ∀ y, PhysicalOrbit (G:=G) a y →
      ({x | PhysicalOrbit (G:=G) a x ∧ E.r y x} : Set Ω).encard ≤ (k : ℕ∞)

set_option maxHeartbeats 2500000 in
theorem physical_odd_balanced_iff_finite_triangle_saturation
    (E : Setoid Ω) (e : ℕ → G) (he : Surjective e)
    (m : Ω → Ω) (hi : Involutive m) (hOrb : ∀ x, PhysicalOrbit (G:=G) x (m x))
    (hLeg : ∀ x, m x≠x → ¬ E.r x (m x))
    (C : Set Ω) (hInv : ∀ (g : G) (x : Ω), g • x ∈ C ↔ x ∈ C)
    (a : Ω) (ha : a ∈ C)
    (hTerm :
      (∀ x y, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
        m x=x → m y=y → E.r x y) ∧
      (∀ x y u, PhysicalOrbit (G:=G) a x → PhysicalOrbit (G:=G) a y →
        PhysicalOrbit (G:=G) a u → x≠y → m x=x → m y=y → m u≠u →
        ¬ E.r x u → ¬ E.r (m u) y → False)) :
    physicalOddBalancedOrbit (G:=G) E a ↔
      physicalOrbitCount e a ≠ ⊤ ∧ ∃ x ∈ triangleRootSet (G:=G) E m C, PhysicalOrbit (G:=G) a x := by
  classical
  let O := {x | PhysicalOrbit (G:=G) a x}
  have hOcard : physicalOrbitCount e a = (O.encard : ℝ≥0∞) :=
    orbitCount_eq_physical_encard e he a
  have hLoc (hF : O.Finite) :
      physicalOddBalancedOrbit (G:=G) E a ↔
        ∃ x ∈ triangleRootSet (G:=G) E m C, PhysicalOrbit (G:=G) a x := by
    let _ := hF.fintype
    let P := E.comap (Subtype.val : O → Ω)
    let g (x : O) : O := ⟨m x.1,physicalOrbit_trans x.2 (hOrb x.1)⟩
    let M : TerminalPairing P :=
      ⟨g,fun x => Subtype.ext (hi x.1),fun x hx => hLeg x.1 (fun h => hx (Subtype.ext h)),
        fun x y hx hy => hTerm.1 x.1 y.1 x.2 y.2 (congrArg Subtype.val hx) (congrArg Subtype.val hy),
        fun x y u hne hx hy hu he' he'' => hTerm.2 x.1 y.1 u.1 x.2 y.2 u.2
          (fun h => hne (Subtype.ext h)) (congrArg Subtype.val hx) (congrArg Subtype.val hy)
          (fun h => hu (Subtype.ext h)) he' he''⟩
    have hCard : O.encard = (Fintype.card O : ℕ) := ENat.card_eq_coe_fintype_card
    have hBlocks (y : O) :
        ({x | PhysicalOrbit (G:=G) a x ∧ E.r y.1 x} : Set Ω).encard = ((M.part y).card : ℕ) := by
      have hImg : (Subtype.val : O → Ω) '' (M.part y : Set O) =
          {x | PhysicalOrbit (G:=G) a x ∧ E.r y.1 x} := by
        ext x
        constructor
        · rintro ⟨z,hz,rfl⟩
          exact ⟨z.2,(M.mem_part y z).mp hz⟩
        · rintro ⟨hx,hEx⟩
          exact ⟨⟨x,hx⟩,(M.mem_part y _).mpr hEx,rfl⟩
      rw [← hImg,Subtype.val_injective.encard_image,Set.encard_coe_eq_coe_finsetCard]
    have hOdd :
        physicalOddBalancedOrbit (G:=G) E a ↔
          ∃ k : ℕ, Fintype.card O=2*k+1 ∧ ∀ y : O, (M.part y).card≤k := by
      constructor
      · rintro ⟨k,hk,hb⟩
        have hc : (Fintype.card O : ℕ∞) = (↑(2*k+1 : ℕ) : ℕ∞) := hCard.symm.trans hk
        refine ⟨k,by exact_mod_cast hc,fun y => ?_⟩
        have hp := hb y.1 y.2
        rw [hBlocks y] at hp
        exact_mod_cast hp
      · rintro ⟨k,hk,hb⟩
        refine ⟨k,hCard.trans ?_,fun y hy => ?_⟩
        · exact_mod_cast hk
        · rw [hBlocks ⟨y,hy⟩]
          exact_mod_cast hb ⟨y,hy⟩
    rw [hOdd,← M.triangle_iff_odd_balanced]
    constructor
    · rintro ⟨x,hx,u,hu,he₁,he₂⟩
      have hxC : x.1∈C := by obtain ⟨k,hk⟩ := x.2; exact hk.symm ▸ (hInv k a).mpr ha
      obtain ⟨k,hk⟩ := physicalOrbit_trans (physicalOrbit_symm x.2) u.2
      exact ⟨x.1,⟨hxC,congrArg Subtype.val hx,k,
        hk ▸ (fun hh => hu (Subtype.ext hh)),hk ▸ he₁,hk ▸ he₂⟩,x.2⟩
    · rintro ⟨x,hx,ho⟩
      obtain ⟨_,hfix,k,hu,h₁,h₂⟩ := hx
      let xx : O := ⟨x,ho⟩
      let uu : O := ⟨k • x,physicalOrbit_trans ho ⟨k,rfl⟩⟩
      exact ⟨xx,Subtype.ext hfix,uu,fun h => hu (congrArg Subtype.val h),h₁,h₂⟩
  constructor
  · intro H
    have ⟨k,hk,_⟩ := H
    have hF : O.Finite := encard_ne_top_iff.mp (by rw [show O.encard= _ from hk]; exact ENat.natCast_ne_top _)
    refine ⟨?_,(hLoc hF).mp H⟩
    rw [hOcard,show O.encard= _ from hk]
    exact ENat.toENNReal_ne_top.mpr (ENat.natCast_ne_top _)
  · rintro ⟨hf,HT⟩
    have hF : O.Finite := encard_ne_top_iff.mp (fun h => hf (by rw [hOcard,h,ENat.toENNReal_top]))
    exact (hLoc hF).mpr HT

end ActualOddBalancedOrbits
#print axioms physical_odd_balanced_iff_finite_triangle_saturation


section ActualCountableOddOptima
open InvariantsUniversality.Transport.SharpRepair
variable {G Ω : Type*} [Group G] [Countable G] [MulAction G Ω]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]

def violationScore (μ : Measure Ω) (E : Setoid Ω) (f : Ω → Ω) : ℝ≥0∞ :=
  μ {x | ¬ E.r x (f x)}

noncomputable def physicalEdgeValue (G : Type*) [Group G] [MulAction G Ω]
    (μ : Measure Ω) (E : Setoid Ω) : ℝ≥0∞ :=
  ⨆ q : {q : Measure (Ω × Ω) // q.fst ≤ μ ∧ q.snd ≤ μ ∧
    ∀ᵐ z ∂q, orbitMultipartiteEdge (G:=G) E z.1 z.2}, q.1 univ

theorem orbit_member_success_graph (μ : Measure Ω) (E : Setoid Ω)
    (hE : MeasurableSet {p : Ω × Ω | E.r p.1 p.2})
    (f : Ω → Ω) (hf : MeasurePreserving f μ μ)
    (hOrb : ∀ x, PhysicalOrbit (G:=G) x (f x))
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x)) :
    ∃ q : Measure (Ω × Ω), q.fst ≤ μ ∧ q.snd ≤ μ ∧
      (∀ᵐ z ∂q, orbitMultipartiteEdge (G:=G) E z.1 z.2) ∧ q univ = violationScore μ E f := by
  let M := {x | ¬ E.r x (f x)}
  have hM : MeasurableSet M := ((measurable_id.prodMk hf.measurable) hE).compl
  let j (x : Ω) := (x,f x)
  have hj : Measurable j := measurable_id.prodMk hf.measurable
  let q := (μ.restrict M).map j
  have hFst : q.fst ≤ μ := by
    change ((μ.restrict M).map j).map Prod.fst ≤ μ
    rw [Measure.map_map measurable_fst hj]
    have he : Prod.fst ∘ j = id := rfl
    rw [he,Measure.map_id]
    exact Measure.restrict_le_self
  have hSnd : q.snd ≤ μ := by
    change ((μ.restrict M).map j).map Prod.snd ≤ μ
    rw [Measure.map_map measurable_snd hj]
    have he : Prod.snd ∘ j = f := rfl
    rw [he]
    exact (Measure.map_mono (μ:=μ.restrict M) (ν:=μ) Measure.restrict_le_self hf.measurable).trans_eq hf.map_eq
  refine ⟨q,hFst,hSnd,?_,?_⟩
  · apply (ae_map_iff hj.aemeasurable (orbitMultipartiteEdge_borel E hE hAction)).mpr
    filter_upwards [ae_restrict_mem hM] with x hx
    exact ⟨hOrb x,hx⟩
  · rw [show q=(μ.restrict M).map j from rfl,Measure.map_apply hj MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rfl

set_option maxHeartbeats 2400000 in
/-- Both exact optima of the printed odd correction restricted to the
countable action part, with the literal balanced finite-odd-orbit set,
physical measure-preserving realizers, and reciprocal-orbit integral. -/
theorem countable_odd_both_optima_and_exact_correction
    (μ : Measure Ω) [IsFiniteMeasure μ] (x₀ : Ω)
    (E : Setoid Ω) (hE : MeasurableSet {z : Ω × Ω | E.r z.1 z.2})
    (hAction : ∀ g : G, Measurable (fun x : Ω => g • x))
    (hPres : ∀ g : G, μ.map (fun x : Ω => g • x)=μ)
    (e : ℕ → G) (he : Surjective e) :
    let L := {x | physicalOddBalancedOrbit (G:=G) E x}
    let c := ∫⁻ x in L, (physicalOrbitCount e x)⁻¹ ∂μ
    ∃ f m : Ω → Ω, MeasurePreserving f μ μ ∧ MeasurePreserving m μ μ ∧
      (∀ x, (f^[6]) x=x) ∧ Involutive m ∧
      (∀ x, PhysicalOrbit (G:=G) x (f x)) ∧ (∀ x, PhysicalOrbit (G:=G) x (m x)) ∧
      violationScore μ E f = physicalEdgeValue G μ E ∧
      violationScore μ E m + c = physicalEdgeValue G μ E ∧
      (∀ t : Ω → Ω, MeasurePreserving t μ μ →
        (∀ x, PhysicalOrbit (G:=G) x (t x)) → violationScore μ E t ≤ violationScore μ E f) ∧
      (∀ t : Ω → Ω, MeasurePreserving t μ μ → Involutive t →
        (∀ x, PhysicalOrbit (G:=G) x (t x)) → violationScore μ E t ≤ violationScore μ E m) := by
  classical
  intro L c
  obtain ⟨m,hm,hI,hMOrb,hMLeg,C,hC,hCA,hInv,hTerm⟩ :=
    countable_pmp_terminal_multipartite_matching μ x₀ E hE hAction hPres
  obtain ⟨f,hf,hPow,hFOrb,hFLeg,hSuc⟩ :=
    global_borel_triangle_patch μ E hE hAction hPres m hm.measurable hI hMOrb hMLeg C hC hTerm
  obtain ⟨A,B,hA,hB,hCover,hCost⟩ :=
    countable_odd_cover_certificate μ E hE hAction m f hm hf.measurable hI hMOrb hMLeg C hC hCA hInv hTerm hSuc
  have hfEq : {x | ¬ E.r x (f x)} = {x | f x≠x} := Set.ext fun x =>
    ⟨fun h e => h (e.symm ▸ E.refl x), hFLeg x⟩
  have hmEq : {x | ¬ E.r x (m x)} = {x | m x≠x} := Set.ext fun x =>
    ⟨fun h e => h (e.symm ▸ E.refl x), hMLeg x⟩
  let U := triangleRootSet (G:=G) E m C
  let S := {x | ∃ y ∈ U, PhysicalOrbit (G:=G) x y}
  let F := {x : Ω | physicalOrbitCount e x≠⊤}
  have hU : MeasurableSet U := triangleRootSet_borel E m hm.measurable hE C hC hAction
  have hF : MeasurableSet F := (physicalOrbitCount_measurable e hAction (measurableSet_singleton _)).compl
  have hUnique (x : Ω) (hx : x∈U) (y : Ω) (hy : y∈U) (h : PhysicalOrbit (G:=G) x y) : x=y :=
    (triangle_root_unique_in_orbit E m C hTerm hx h hy.2.1).symm
  have hCorr : μ U=c := by
    have hc := (physical_orbit_transversal_counting μ e he hAction hPres U hU hUnique).2
    have hLS : L =ᵐ[μ] F ∩ S := by
      filter_upwards [hCA] with x hx
      exact propext (physical_odd_balanced_iff_finite_triangle_saturation E e he m hI hMOrb hMLeg
        C hInv x hx (hTerm x hx))
    change μ U=∫⁻ x in L, (physicalOrbitCount e x)⁻¹ ∂μ
    rw [Measure.restrict_congr_set hLS,← Measure.restrict_restrict hF,← lintegral_indicator hF]
    rw [hc]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ F
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,not_ne_iff.mp (show ¬ physicalOrbitCount e x≠⊤ from hx),ENNReal.inv_top]
  have hGap : violationScore μ E f=violationScore μ E m+μ U := by
    have hDisj : Disjoint {x | m x≠x} U := by
      apply disjoint_left.mpr
      intro x hx hu
      exact (show m x≠x from hx) hu.2.1
    unfold violationScore
    rw [hfEq,hmEq,show {x | f x≠x} = {x | m x≠x} ∪ U from Set.ext hSuc,
      measure_union hDisj hU]
  have hUpperQ (q : Measure (Ω × Ω)) (hx : q.fst ≤ μ) (hy : q.snd ≤ μ)
      (h : ∀ᵐ z ∂q, orbitMultipartiteEdge (G:=G) E z.1 z.2) : q univ ≤ violationScore μ E f := by
    have hX := ae_of_ae_map measurable_fst.aemeasurable ((Measure.absolutelyContinuous_of_le hx).ae_le hCA)
    have hY := ae_of_ae_map measurable_snd.aemeasurable ((Measure.absolutelyContinuous_of_le hy).ae_le hCA)
    have hC' : ∀ᵐ z ∂q, z.1 ∈ A ∨ z.2 ∈ B := by
      filter_upwards [hX,hY,h] with z hx hy hz
      exact hCover z.1 hx z.2 hy hz
    rw [violationScore,hfEq,← hCost]
    exact strip_cover_bounds_plan q μ μ A B hA hB hx hy hC'
  obtain ⟨p,hX,hY,hp,hpMass⟩ := orbit_member_success_graph μ E hE f hf hFOrb hAction
  have hMax : violationScore μ E f=physicalEdgeValue G μ E := by
    apply le_antisymm
    · rw [← hpMass]
      exact le_iSup (fun q : {q : Measure (Ω × Ω) // q.fst ≤ μ ∧ q.snd ≤ μ ∧
        ∀ᵐ z ∂q, orbitMultipartiteEdge (G:=G) E z.1 z.2} => q.1 univ) ⟨p,hX,hY,hp⟩
    · exact iSup_le (fun q => hUpperQ q.1 q.2.1 q.2.2.1 q.2.2.2)
  refine ⟨f,m,hf,hm,hPow,hI,hFOrb,hMOrb,hMax,?_,?_,?_⟩
  · rw [← hCorr,← hGap,hMax]
  · intro t ht hTOrb
    change μ {x | ¬ E.r x (t x)} ≤ μ {x | ¬ E.r x (f x)}
    rw [hfEq,← hCost]
    exact pmp_map_violation_le_strip_cost μ E C A B hC hCA hB hCover t ht hTOrb
  · exact countable_borel_involution_no_better_than_terminal μ E hE hAction hPres m f hm hf hI hPow
      hMOrb hFOrb hMLeg hFLeg C hC hCA hInv hTerm hSuc

end ActualCountableOddOptima
#print axioms countable_odd_both_optima_and_exact_correction

end InvariantsUniversality.Transport.OddCorrection
