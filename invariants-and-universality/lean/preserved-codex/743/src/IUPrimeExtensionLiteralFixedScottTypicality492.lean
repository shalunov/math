import IUPrimeExtensionLiteralFixedScottClass492

open Set Function Filter MeasureTheory Ordinal Order Topology
open scoped Classical Topology

namespace InvariantsUniversality.PrimeExtension

/-- The genuine rank comparison is always at the empty tuple, with the
original fixed Borel structure observation evaluated at both actual inputs. -/
def StructureRankZeroPair (f : Cantor → StructureTape) (a : CountableRank) : Set CantorPair :=
  {p | backForth a.val (f p.1) (Fin.elim0 : NatTuple 0) (f p.2) (Fin.elim0 : NatTuple 0)}

theorem structureRankZeroPair_borel {f : Cantor → StructureTape} (hf : Measurable f)
    (a : CountableRank) : MeasurableSet (StructureRankZeroPair f a) :=
  (backForth_borel a.val a.property Fin.elim0 Fin.elim0).preimage
    ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))

private theorem tupleStable_borel_exact {f : Cantor → StructureTape} (hf : Measurable f)
    (a : CountableRank) : MeasurableSet (tupleStable f a) := by
  have step (k : ℕ) (u v : NatTuple k) :
      MeasurableSet {p : CantorPair | backForth a.val (f p.1) u (f p.2) v →
        backForth (Order.succ a.val) (f p.1) u (f p.2) v} :=
    ((measurableSet_setOfPred.1 (tupleAgreement_borel hf a ⟨k,u,v⟩)).imp
      (measurableSet_setOfPred.1 (tupleAgreement_borel hf (nextCountableRank a) ⟨k,u,v⟩))).setOf
  exact (Measurable.forall fun k => Measurable.forall fun u => Measurable.forall fun v =>
    measurableSet_setOfPred.1 (step k u v)).setOf

/-- Countable-rank Borel pair comparison supplied at every fixed rank by
the single-row theorem implies one actual isomorphism class on a Borel conull
set. The use of Fubini is on the Borel *comparison and stability* pair event,
not on the generally non-Borel isomorphism graph. -/
theorem structureClass_Haar_of_all_bounded_pair_agreements {f : Cantor → StructureTape}
    (hf : Measurable f) (hRank : ∀ a, StructureRankZeroPair f a ∈ ae fairPair) :
    ∃ z : Cantor, MeasurableSet {x | structureIso (f z) (f x)} ∧
      {x | structureIso (f z) (f x)} ∈ ae JPCube.fairHaar := by
  obtain ⟨a,ha⟩ := stable_step_Haar hf
  have m : MeasurableSet (tupleStable f a ∩ StructureRankZeroPair f a) :=
    (tupleStable_borel_exact hf a).inter (structureRankZeroPair_borel hf a)
  have hpair : (tupleStable f a ∩ StructureRankZeroPair f a) ∈ ae fairPair :=
    inter_mem ha (hRank a)
  obtain ⟨z,hz⟩ := ((Measure.ae_prod_iff_ae_ae m).mp hpair).exists
  refine ⟨z, (structureIso_rightClass_borel (f z)).preimage hf, ?_⟩
  exact hz.mono (fun _ hp => structureIso_of_stable_emptyBackForth hp.1 hp.2)

/-- The parallel category conclusion uses Kuratowski--Ulam on the same
kind of Borel pair event; it does not identify the Haar and category bases. -/
theorem structureClass_category_of_all_bounded_pair_agreements {f : Cantor → StructureTape}
    (hf : Measurable f) (hRank : ∀ a, StructureRankZeroPair f a ∈ residual CantorPair) :
    ∃ z : Cantor, MeasurableSet {x | structureIso (f z) (f x)} ∧
      {x | structureIso (f z) (f x)} ∈ residual Cantor := by
  obtain ⟨a,ha⟩ := stable_step_category hf
  have m : MeasurableSet (tupleStable f a ∩ StructureRankZeroPair f a) :=
    (tupleStable_borel_exact hf a).inter (structureRankZeroPair_borel hf a)
  have hpair : (tupleStable f a ∩ StructureRankZeroPair f a) ∈ residual CantorPair :=
    inter_mem ha (hRank a)
  have hsec := (comeager_pair_iff_sections m).mp hpair
  obtain ⟨z,hz⟩ := (dense_of_mem_residual hsec).nonempty
  refine ⟨z, (structureIso_rightClass_borel (f z)).preimage hf, ?_⟩
  exact mem_of_superset hz (fun _ hp => structureIso_of_stable_emptyBackForth hp.1 hp.2)

#print axioms structureRankZeroPair_borel
#print axioms structureClass_Haar_of_all_bounded_pair_agreements
#print axioms structureClass_category_of_all_bounded_pair_agreements

end InvariantsUniversality.PrimeExtension
