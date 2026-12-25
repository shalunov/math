import IUGregoryActualGroundSlotRead
import IUGregoryActualCollapseCommitmentRows
import IUGregoryActualEnumerationReadTop


namespace InvariantsUniversality.GregoryCollapse.CollapseCondition
open Set Function EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open scoped Classical
universe groundBorelCodeU
variable {D : Type groundBorelCodeU} [Infinite D]

/-- On a countably infinite ground support, every present actual
Borel test that accepts all injective enumerations is top already in
the true finite-tuple RO, with no transfer between analytic codes. -/
theorem ground_enumeration_Borel_code_top [Countable D]
    (g : D→Cantor) (gi : Injective g) (c : EnumerationTest)
    (accept : ∀ q : ValueList,Injective q→ range q=range g→c.eval q) :
    enumerationBooleanValue (groundBitEvent g) c=⊤ := by
  let U (i : ℕ) : Set (PosetRO (CollapseCondition D)) := range (slotEvent i)
  let W (a : D) : Set (PosetRO (CollapseCondition D)) := range (fun i=>slotEvent i a)
  let C := range U∪range W
  have count : C.Countable := (countable_range _).union (countable_range _)
  have covers : ∀ T∈C,sSup T=⊤ := by
    rintro _ (⟨i,rfl⟩|⟨a,rfl⟩)
    · change sSup (range (slotEvent i))=⊤
      rw [sSup_range]
      exact (slotEvents_partition i).1
    · change sSup (range (fun i=>slotEvent i a))=⊤
      rw [sSup_range]
      exact (groundEvents_partition a).1
  apply enumerationBooleanValue_top_of_reads (groundBitEvent g) c C count covers
  intro R hit
  have rows (i : ℕ) : ∃ a : D,slotEvent i a∈R.yes := by
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := hit (U i) (Or.inl ⟨i,rfl⟩)
    exact ⟨a,ha⟩
  choose a ha using rows
  have onto : Surjective a := by
    intro d
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := hit (W d) (Or.inr ⟨d,rfl⟩)
    refine ⟨i,?_⟩
    by_contra ne
    have dd := (disjoint_iff.mp ((slotEvents_partition i).2 (a i) d ne))
    exact R.zero (dd ▸ R.meet (ha i) hi)
  have inj : Injective a := by
    intro i j same
    by_contra ne
    have dd := (disjoint_iff.mp ((groundEvents_partition (a i)).2 i j ne))
    have hj : slotEvent j (a i)∈R.yes := by
      rw [same]
      exact ha j
    exact R.zero (dd ▸ R.meet (ha i) hj)
  let q := booleanReadEnumeration R (groundBitEvent g)
  have read (i : ℕ) : q i=g (a i) := groundRead_of_slot g R i (a i) (ha i)
  have qInj : Injective q := by
    intro i j eq
    exact inj (gi ((read i).symm.trans (eq.trans (read j))))
  have qRange : range q=range g := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨a i,(read i).symm⟩
    · rintro ⟨d,rfl⟩
      obtain ⟨i,rfl⟩ := onto d
      exact ⟨i,read i⟩
  exact accept q qInj qRange

end InvariantsUniversality.GregoryCollapse.CollapseCondition
#print axioms InvariantsUniversality.GregoryCollapse.CollapseCondition.ground_enumeration_Borel_code_top

namespace InvariantsUniversality.GregoryFragment
open Set Function EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost
open scoped Classical
universe modelPullU

/-- A reflected Borel code whose literal ground collapse tests bound
every infinite real support also bounds every original bit-tape model
of its finite-condition sentence. The carrier is not silently assumed
to come with real names: use the actual injective bit map and its
standard range equivalence. -/
theorem countable_model_of_literal_borel_potential_bound (b : EnumerationTest)
    (bound : ∀ (S : Set Cantor) [Infinite S],
      enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤ →
        S.Countable)
    {D : Type modelPullU} [Infinite D] (g : D→Cantor) (inj : Injective g)
    (real : (b.forceFormula 0).realize (bitTape g) (Fin.elim0 : Fin 0→D)) :
    Countable D := by
  let e := Equiv.ofInjective g inj
  have read (d : D) : (e d).val=g d := rfl
  have hRel (k l : ℕ) (t : Fin k→D) :
      bitTape g k l t↔bitTape (Subtype.val : range g→Cantor) k l (e∘t) := by
    simp only [bitTape,Function.comp_apply,read]
  have raw := (Formula.realize_iff_of_surjective (bitTape g)
    (bitTape (Subtype.val : range g→Cantor)) e e.surjective
    (fun _ _=>⟨congrArg e,fun h => e.injective h⟩) hRel (b.forceFormula 0) (Fin.elim0 : Fin 0→D)).mp real
  have em : (e∘(Fin.elim0 : Fin 0→D))=(Fin.elim0 : Fin 0→ range g) := funext fun i => Fin.elim0 i
  rw [em] at raw
  let _ : Infinite (range g) := Infinite.of_injective e e.injective
  have agrees := (EnumerationTest.forceFormula_exact (Subtype.val : range g→Cantor) b
    (Fin.elim0 : Fin 0→ range g)).mp raw
  have top := (CollapseCondition.literalBorelForcesTop_iff_actualEmpty
    (Subtype.val : range g→Cantor) b).mpr agrees
  let _ : Countable (range g) := bound (range g) top
  exact e.injective.countable

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.countable_model_of_literal_borel_potential_bound

namespace InvariantsUniversality.GregoryCollapse.CollapseCondition
open Set Function EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open scoped Classical
universe arbitraryInjectiveGroundU
variable {D : Type arbitraryInjectiveGroundU} [Infinite D]

/-- Injectivity is forced even when the ground support is uncountable.
Only the countably many true slot partitions are required; no cover
indexed by all ground points and no external enumeration of D is used. -/
theorem actualCollapse_original_injective_code_top (g : D→Cantor) (gi : Injective g)
    (c : EnumerationTest) (read : ∀ q : ValueList,c.eval q↔Injective q) :
    enumerationBooleanValue (groundBitEvent g) c=⊤ := by
  let U (i : ℕ) : Set (PosetRO (CollapseCondition D)) := range (slotEvent i)
  have ct : (range U).Countable := countable_range _
  have covers : ∀ T∈range U,sSup T=⊤ := by
    rintro _ ⟨i,rfl⟩
    change sSup (range (slotEvent i))=⊤
    rw [sSup_range]
    exact (slotEvents_partition i).1
  apply enumerationBooleanValue_top_of_reads (groundBitEvent g) c (range U) ct covers
  intro R meet
  have rows (i : ℕ) : ∃ a : D,slotEvent i a∈R.yes := by
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := meet (U i) (mem_range_self i)
    exact ⟨a,ha⟩
  choose a ha using rows
  let q := booleanReadEnumeration R (groundBitEvent g)
  have val (i : ℕ) : q i=g (a i) := groundRead_of_slot g R i (a i) (ha i)
  apply (read q).mpr
  intro i j same
  have e : a i=a j := gi ((val i).symm.trans (same.trans (val j)))
  by_contra ne
  have hj : slotEvent j (a i)∈R.yes := by
    rw [e]
    exact ha j
  have disj := disjoint_iff.mp ((groundEvents_partition (a i)).2 i j ne)
  exact R.zero (disj ▸ R.meet (ha i) hj)

end InvariantsUniversality.GregoryCollapse.CollapseCondition

#print axioms InvariantsUniversality.GregoryCollapse.CollapseCondition.actualCollapse_original_injective_code_top
