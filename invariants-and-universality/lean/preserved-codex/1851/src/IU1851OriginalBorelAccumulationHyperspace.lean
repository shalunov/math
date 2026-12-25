import IU1851CompactSubsetOfActualKRealization
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

/-- Coordinate code of the original compact hyperspace: the bit at a
finite clopen cylinder says whether the compact set meets it. -/
abbrev CompactHitCode := Finset (ℕ×Bool) → Bool

noncomputable def compactHitCode (F : Set Cantor) : CompactHitCode := by
  classical
  exact fun U => decide ((F∩finiteCylinder U).Nonempty)

theorem compactHitCode_true_iff (F : Set Cantor) (U : Finset (ℕ×Bool)) :
    compactHitCode F U=true ↔ (F∩finiteCylinder U).Nonempty := by
  classical
  simp [compactHitCode]

def decodeCompactHit (c : CompactHitCode) : Set Cantor :=
  {p | ∀ U : Finset (ℕ×Bool), p∈finiteCylinder U → c U=true}

theorem decodeCompactHit_compactHitCode {F : Set Cantor} (hF : IsClosed F) :
    decodeCompactHit (compactHitCode F)=F := by
  apply Set.Subset.antisymm
  · intro p hp
    by_contra hn
    obtain ⟨U,hpU,hUF⟩ := exists_finiteCylinder_subset_of_mem_nhds
      (hF.isOpen_compl.mem_nhds hn)
    obtain ⟨q,hqF,hqU⟩ := (compactHitCode_true_iff F U).1 (hp U hpU)
    exact (hUF hqU) hqF
  · intro p hp U hU
    exact (compactHitCode_true_iff F U).2 ⟨p,hp,hU⟩

theorem isClosed_decodeCompactHit (c : CompactHitCode) : IsClosed (decodeCompactHit c) := by
  have e : decodeCompactHit c = ⋂ U : {U : Finset (ℕ×Bool) // c U ≠ true},
      (finiteCylinder U.val)ᶜ := by
    classical
    ext p
    constructor
    · intro hp
      apply mem_iInter.2
      intro U hU
      exact U.property (hp U.val hU)
    · intro hp U hU
      by_contra hn
      exact (mem_iInter.1 hp ⟨U,hn⟩) hU
  rw [e]
  exact isClosed_iInter fun U => (isClopen_finiteCylinder U.val).isOpen.isClosed_compl

/-- The cylinder hits of the accumulation set are exactly infinitude
on the original coordinates in that cylinder. -/
theorem accumulation_hits_iff_infinite {N : Type*} {e : N→Cantor} (he : Injective e)
    (A : Set N) {V : Set Cantor} (hV : IsClopen V) :
    (accumulation e A∩V).Nonempty ↔ (A∩e ⁻¹' V).Infinite := by
  constructor
  · rintro ⟨p,hpA,hpV⟩ hf
    have hp := accumulation_inter_preimage_of_isOpen hV.isOpen hpV hpA
    have h0 := accumulationSet_finite_eq_empty (hf.image e)
    exact (notMem_empty p) (h0 ▸ hp)
  · intro hi
    obtain ⟨p,hp⟩ := accumulation_nonempty_of_infinite he hi
    have hSub : e '' (A∩e ⁻¹' V) ⊆ V := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    exact ⟨p,accumulation_mono inter_subset_left hp,
      closure_minimal hSub hV.isClosed (accumulationSet_subset_closure _ hp)⟩

def bitSubset {N : Type*} (a : N→Bool) : Set N := {i | a i=true}

def analyticIdealCodes {N : Type*} (I : PrintedIdeal N) : Set (N→Bool) :=
  {a | bitSubset a∈I.carrier}

noncomputable def accumulationHitRead {N : Type*} (e : N→Cantor) (a : N→Bool) :
    CompactHitCode := compactHitCode (accumulation e (bitSubset a))

section Borel

variable {N : Type*} [Countable N]

local instance bitMeasurable : MeasurableSpace (N→Bool) := borel _
local instance bitBorel : BorelSpace (N→Bool) := ⟨rfl⟩
local instance codeMeasurable : MeasurableSpace CompactHitCode := borel _
local instance codeBorel : BorelSpace CompactHitCode := ⟨rfl⟩

theorem measurableSet_infinite_read (B : Set N) :
    MeasurableSet {a : N→Bool | (bitSubset a∩B).Infinite} := by
  classical
  have eq : {a : N→Bool | (bitSubset a∩B).Infinite} =
      ⋂ F : Finset N, ⋃ i : {i : N // i∉F ∧ i∈B}, {a : N→Bool | a i.val=true} := by
    ext a
    constructor
    · intro ha
      apply mem_iInter.2
      intro F
      by_contra h
      apply ha
      apply F.finite_toSet.subset
      intro i hi
      by_contra hn
      exact h (mem_iUnion.2 ⟨⟨i,hn,hi.2⟩,hi.1⟩)
    · intro ha hf
      obtain ⟨i,hi⟩ := mem_iUnion.1 (mem_iInter.1 ha hf.toFinset)
      have h : i.val∈bitSubset a∩B := ⟨hi,i.property.2⟩
      exact i.property.1 (hf.mem_toFinset.2 h)
  rw [eq]
  refine MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun i => ?_
  exact (isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply (A := fun _ : N => Bool) i.val) |>.measurableSet

/-- Borel in the original membership bits, simultaneously for all
clopen cylinder hit coordinates of the compact output. -/
theorem measurable_accumulationHitRead {e : N→Cantor} (he : Injective e) :
    Measurable (accumulationHitRead e) := by
  have hBasis := isTopologicalBasis_pi
    (fun _ : Finset (ℕ×Bool) => isTopologicalBasis_singletons Bool)
  change @Measurable (N→Bool) CompactHitCode _ (borel CompactHitCode) _
  rw [hBasis.borel_eq_generateFrom]
  apply measurable_generateFrom
  intro B hB
  obtain ⟨D,F,hD,rfl⟩ := hB
  have eq : accumulationHitRead e ⁻¹' ((F : Set (Finset (ℕ×Bool))).pi D) =
      ⋂ A∈F, {a | accumulationHitRead e a A∈D A} := by
    ext a
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,mem_iInter,mem_ofPred_eq]
  rw [eq]
  apply F.measurableSet_biInter
  intro A hA
  obtain ⟨b,hb⟩ := hD A hA
  rw [hb]
  cases b with
  | false =>
    have hEq : {a : N→Bool | accumulationHitRead e a A∈({false} : Set Bool)} =
        {a | (bitSubset a∩e ⁻¹' finiteCylinder A).Infinite}ᶜ := by
      ext a
      change accumulationHitRead e a A=false ↔ ¬ (bitSubset a∩e ⁻¹' finiteCylinder A).Infinite
      rw [← (accumulation_hits_iff_infinite he (bitSubset a) (isClopen_finiteCylinder A)),
        ← compactHitCode_true_iff]
      change accumulationHitRead e a A=false ↔ accumulationHitRead e a A≠true
      cases accumulationHitRead e a A <;> simp
    rw [hEq]
    exact (measurableSet_infinite_read _).compl
  | true =>
    have hEq : {a : N→Bool | accumulationHitRead e a A∈({true} : Set Bool)} =
        {a | (bitSubset a∩e ⁻¹' finiteCylinder A).Infinite} := by
      ext a
      exact (compactHitCode_true_iff _ _).trans
        (accumulation_hits_iff_infinite he (bitSubset a) (isClopen_finiteCylinder A))
    rw [hEq]
    exact measurableSet_infinite_read _

end Borel

def compactCodesOf (H : Set Cantor) : Set CompactHitCode :=
  (fun F : Set Cantor => compactHitCode F) '' {F | IsCompact F ∧ F⊆H}

theorem actual_compactCodesOf_eq_ideal_image {N : Type*} {I : PrintedIdeal N}
    (R : CantorRepresentation I) :
    compactCodesOf R.H = accumulationHitRead R.e '' analyticIdealCodes I := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨F,⟨hF,hFH⟩,rfl⟩
    have hHK : R.H⊆accumulation R.e univ := by
      rw [← R.full]
      exact subset_union_left
    have hFK : F⊆accumulation R.e univ := hFH.trans hHK
    obtain ⟨A,hA⟩ := compactSubsetAccumulation_is_accumulation R.discrete hF hFK
    let a (i : N) := decide (i∈A)
    have hSub : bitSubset a=A := by ext i; simp [bitSubset,a]
    have hAcc : accumulation R.e (bitSubset a)=F := hSub.symm ▸ hA
    have hAI : a∈analyticIdealCodes I := (R.ideal_iff _).2 (by rwa [hAcc])
    exact ⟨a,hAI,congrArg compactHitCode hAcc⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨accumulation R.e (bitSubset a),
      ⟨(accumulationSet_isClosed _).isCompact,(R.ideal_iff _).1 ha⟩,rfl⟩

/-- An actual compact membership relation is closed in the cylinder
code and the point, including the code of the empty compact. This is
the limit read used by the original Christensen prefix proof. -/
theorem isClosed_decodeCompactHit_membership :
    IsClosed {q : CompactHitCode×Cantor | q.2∈decodeCompactHit q.1} := by
  let B (U : Finset (ℕ×Bool)) : Set (CompactHitCode×Cantor) :=
    (Prod.snd ⁻¹' (finiteCylinder U)ᶜ) ∪
      ((fun q : CompactHitCode×Cantor => q.1 U) ⁻¹' ({true} : Set Bool))
  have e : {q : CompactHitCode×Cantor | q.2∈decodeCompactHit q.1} = ⋂ U,B U := by
    classical
    ext q
    constructor
    · intro h
      apply mem_iInter.2
      intro U
      by_cases hU : q.2∈finiteCylinder U
      · exact Or.inr ((mem_singleton_iff.2 (h U hU)))
      · exact Or.inl hU
    · intro h U hU
      exact (mem_singleton_iff.1 ((mem_iInter.1 h U).resolve_left (fun hN => hN hU)))
  rw [e]
  exact isClosed_iInter fun U =>
    ((isClopen_finiteCylinder U).isOpen.isClosed_compl.preimage continuous_snd).union
      ((isClosed_discrete ({true} : Set Bool)).preimage ((continuous_apply U).comp continuous_fst))

section Analytic

variable {N : Type*} [Countable N]

local instance bitMeasurableAnalytic : MeasurableSpace (N→Bool) := borel _
local instance bitBorelAnalytic : BorelSpace (N→Bool) := ⟨rfl⟩
local instance codeMeasurableAnalytic : MeasurableSpace CompactHitCode := borel _
local instance codeBorelAnalytic : BorelSpace CompactHitCode := ⟨rfl⟩
local instance baireMeasurable : MeasurableSpace (ℕ→ℕ) := borel _
local instance baireBorel : BorelSpace (ℕ→ℕ) := ⟨rfl⟩

theorem actual_compactCodesOf_analytic {I : PrintedIdeal N} (R : CantorRepresentation I)
    (hI : AnalyticSet (analyticIdealCodes I)) : AnalyticSet (compactCodesOf R.H) := by
  have hNE : (analyticIdealCodes I).Nonempty := by
    refine ⟨fun _ => false,?_⟩
    have h0 : bitSubset (fun _ : N => false)=∅ := by ext i; simp [bitSubset]
    change bitSubset (fun _ : N => false)∈I.carrier
    rw [h0]
    exact I.finite_mem finite_empty
  rw [AnalyticSet] at hI
  rcases hI with h0 | ⟨f,hf,hr⟩
  · exact (hNE.ne_empty h0).elim
  · have hm : Measurable (accumulationHitRead R.e ∘ f) :=
      (measurable_accumulationHitRead R.injective).comp hf.measurable
    have hA := MeasurableSet.univ.analyticSet_image hm
    rw [image_univ,range_comp,hr] at hA
    rwa [actual_compactCodesOf_eq_ideal_image R]

end Analytic

#print axioms decodeCompactHit_compactHitCode
#print axioms measurable_accumulationHitRead
#print axioms actual_compactCodesOf_eq_ideal_image
#print axioms actual_compactCodesOf_analytic
#print axioms isClosed_decodeCompactHit_membership

end InvariantsUniversality.Return.CountableSeparation
