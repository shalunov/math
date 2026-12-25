import Mathlib.ModelTheory.Topology.Types
import Mathlib.ModelTheory.Encoding
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The topological part of Marker, Lemma 2.1, p. 3, for the base step in
Independent-Classes.tex, `ind:test`. This proves the Cantor embedding with
its Borel structure. The separate Turing bounds are not asserted here. -/

namespace IU.Ch5

open FirstOrder TopologicalSpace

variable {L : Language} [Countable L.Symbols] (T : L.Theory) (n : ℕ)

/-- The basic clopens of the Stone space are indexed by sentences with
finitely many new constants, hence form a countable basis. -/
theorem completeTypePolish : PolishSpace (T.CompleteType (Fin n)) := by
  have : SecondCountableTopology (T.CompleteType (Fin n)) :=
    (CompleteType.isTopologicalBasis_range_typesWith (T := T) (α := Fin n)).secondCountableTopology
      (Set.countable_range _)
  let := metrizableSpaceMetric (T.CompleteType (Fin n))
  infer_instance

/-- An uncountable space of complete n-types contains a closed copy of
Cantor space. The embedding is a homeomorphism onto its image and induces a
measurable embedding for the Borel structure of the type space. -/
theorem markerPerfect (hu : ¬ Countable (T.CompleteType (Fin n))) :
    ∃ τ : (ℕ → Bool) → T.CompleteType (Fin n),
      Continuous τ ∧ Function.Injective τ ∧ Topology.IsClosedEmbedding τ ∧
      @MeasurableEmbedding _ _ inferInstance (borel (T.CompleteType (Fin n))) τ := by
  have := completeTypePolish T n
  obtain ⟨τ, _, hcont, hinj⟩ :=
    (isClosed_univ (X := T.CompleteType (Fin n))).exists_nat_bool_injection_of_not_countable
      (fun h => hu (Set.countable_univ_iff.mp h))
  have emb := hcont.isClosedEmbedding hinj
  let : MeasurableSpace (T.CompleteType (Fin n)) := borel _
  have : BorelSpace (T.CompleteType (Fin n)) := ⟨rfl⟩
  exact ⟨τ, hcont, hinj, emb, emb.measurableEmbedding⟩

end IU.Ch5

#print axioms IU.Ch5.completeTypePolish
#print axioms IU.Ch5.markerPerfect
