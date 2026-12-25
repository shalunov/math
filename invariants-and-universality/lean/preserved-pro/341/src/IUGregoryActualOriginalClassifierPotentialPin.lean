import IUGregoryActualOriginalClosedClassifierBank
import IUGregoryActualPairedCollapseGroundRead
import IUGregoryActualClosedProjectionValue
import IUGregoryActualBorelReadBankCovers

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryPairs InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe boolPinQ

private theorem actual_classifier_witness_decode_measurable :
    Measurable (fun z : ValueList => NamedClosedWitness.decodeJoinedWitness (oddRead z)) := by
  refine measurable_pi_iff.mpr fun i => measurable_to_countable' fun k => ?_
  change MeasurableSet {z | NamedClosedWitness.decodeJoinedWitness (oddRead z) i = k}
  have eq : {z | NamedClosedWitness.decodeJoinedWitness (oddRead z) i = k} =
      {z | (NamedClosedWitness.bankDigit i k).eval z} :=
    Set.ext fun z => (NamedClosedWitness.bankDigit_eval z i k).symm
  rw [eq]
  exact EnumerationTest.eval_borel _

/-- Ground pinning of this actual classifier kills all uncountable
potential rosters. The witness from the actual closed comparison bank
is decoded into the original host code by a genuine Borel name. The
same named classifier, both independent collapse images, and one
actual ground pin are used throughout. -/
theorem actual_pinned_classifier_potential_ranges_countable
    (cH : EnumerationTest) (L : BorelReadBank)
    (S : Set Cantor) [Infinite S] {Q : Type boolPinQ} [CompleteBooleanAlgebra Q]
    (P : IndependentBooleanProduct (PosetRO (CollapseCondition S))
      (PosetRO (CollapseCondition S)) Q)
    (pin : BooleanCodeRangePinnedOn P L {a | cH.eval a})
    (e : ℕ → ForbiddenCylinder) (onto : Surjective e)
    (top : CollapseCondition.potentialProjectionValue (Subtype.val : S → Cantor)
      e (originalClosedBank cH L) = ⊤) : S.Countable := by
  let g : S → Cantor := Subtype.val
  let B := originalClosedClassifierCode cH L
  obtain ⟨C⟩ := (CollapseCondition.actual_commitmentTape_iff_projection_value_top
    g e onto B.forbidden).mpr top
  obtain ⟨W,safe⟩ := CollapseCondition.literalWitnessName_of_commitmentTape C
  let U := CollapseCondition.joinedWitnessName g W
  let K : Set (ValueList × Baire) := {p | AvoidsForbidden B.forbidden p.1 p.2}
  have closedTop : ForcesBorel U
      {z | (evenRead z,NamedClosedWitness.decodeJoinedWitness (oddRead z))∈K} :=
    (CollapseCondition.joinedWitness_forces_exactBank g W K B.forbidden
      (fun _ _ => Iff.rfl)).mpr safe
  let decoder (z : ValueList) := B.decode (NamedClosedWitness.decodeJoinedWitness (oddRead z))
  have md : Measurable decoder :=
    B.continuous_decode.measurable.comp actual_classifier_witness_decode_measurable
  obtain ⟨A,hA⟩ := exists_BorelReadBank md
  let V := A.onName U
  have reads (z : ValueList) (hz : (evenRead z,
      NamedClosedWitness.decodeJoinedWitness (oddRead z))∈K) :
      (evenRead z,A.read z)∈originalClassifierRelation cH L := by
    rw [hA]
    exact B.read _ _ hz
  have bmHost := EnumerationTest.eval_borel cH
  have hostTop : ForcesBorel V {a | cH.eval a} :=
    (A.forces_iff U bmHost).mpr
      (closedTop.monotone (bmHost.preimage A.measurable_read) (fun z hz => (reads z hz).2.1))
  let J : Set ValueList := {z | range (evenRead z) = range (L.read (A.read z))}
  have mJ : MeasurableSet J :=
    measurable_rawRangeSetoid.preimage
      (measurable_evenRead.prodMk (L.measurable_read.comp A.measurable_read))
  have rTop : ForcesBorel U J := closedTop.monotone mJ (fun z hz => (reads z hz).2.2)
  have jointGround : ForcesBorel (pairedName P U U)
      {z | range (evenRead (evenRead z)) = range (evenRead (oddRead z))} :=
    CollapseCondition.actual_paired_collapse_ranges_with_witnesses P g
      (CollapseCondition.literalDigitPartition W) (CollapseCondition.literalDigitPartition W)
  let E : Set ValueList := {z | range (L.read (evenRead z)) = range (L.read (oddRead z))}
  have mE : MeasurableSet E :=
    measurable_rawRangeSetoid.preimage
      ((L.measurable_read.comp measurable_evenRead).prodMk (L.measurable_read.comp measurable_oddRead))
  have forcedPull : ForcesBorel (pairedName P U U) ((A.paired A).read ⁻¹' E) := by
    have h := (forcesBorel_left_on_pair P U rTop).inter
      ((forcesBorel_right_on_pair P U rTop).inter jointGround)
    refine h.monotone (mE.preimage (A.paired A).measurable_read) ?_
    intro z hz
    have hl : range (evenRead (evenRead z)) = range (L.read (A.read (evenRead z))) := hz.1
    have hr : range (evenRead (oddRead z)) = range (L.read (A.read (oddRead z))) := hz.2.1
    have hp : range (evenRead (evenRead z)) = range (evenRead (oddRead z)) := hz.2.2
    change range (L.read (evenRead ((A.paired A).read z))) =
      range (L.read (oddRead ((A.paired A).read z)))
    change range (L.read (((A.paired A).read z) ∘ fun i => 2*i)) =
      range (L.read (((A.paired A).read z) ∘ fun i => 2*i+1))
    rw [A.paired_read_even A,A.paired_read_odd A]
    exact hl.symm.trans (hp.trans hr)
  have coherent := ((A.paired A).forces_iff (pairedName P U U) mE).mpr forcedPull
  rw [A.paired_value A P U U] at coherent
  obtain ⟨a0,_,atGround⟩ := pin V hostTop coherent
  let T : Set ValueList := {z | range (L.read z) = range (L.read a0)}
  have mT : MeasurableSet T :=
    measurable_rawRangeSetoid.preimage
      (L.measurable_read.prodMk (measurable_const (a := L.read a0)))
  have old := (A.forces_iff U mT).mp atGround
  let p : CollapseCondition S := CollapseCondition.empty
  have ppos : condition p ≠ (⊥ : PosetRO (CollapseCondition S)) := by
    intro eq
    exact roSet_bot p ((condition_le_iff p _).mp eq.le)
  let : Nontrivial (PosetRO (CollapseCondition S)) := nontrivial_of_ne _ _ ppos
  have sub : S ⊆ range (L.read a0) := by
    intro x hx
    let a : S := ⟨x,hx⟩
    have occurs := CollapseCondition.actual_collapse_one_ground_value_with_witness g
      (CollapseCondition.literalDigitPartition W) a
    obtain ⟨z,hz⟩ := (rTop.inter (old.inter occurs)).pointExists
    have v1 : range (evenRead z) = range (L.read (A.read z)) := hz.1
    have v2 : range (L.read (A.read z)) = range (L.read a0) := hz.2.1
    have hit : x ∈ range (evenRead z) := hz.2.2
    exact v1.trans v2 ▸ hit
  exact (countable_range _).mono sub

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_pinned_classifier_potential_ranges_countable
