import IU1073Base

/-! The countable ideal and its diagonal in the proof of §10.7.3. -/

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
  (CompilesTape compilesTape_measurable)

variable {Y : Type}

/-- The empty list denotes the computable all-zero tape. -/
def joinList (ψ : ℕ → Y → Cantor) (y : Y) : List ℕ → Cantor
  | [] => fun _ => false
  | i :: l => physicalInterleaveTape (ψ i y) (joinList ψ y l)

theorem joinList_nil_reduces (ψ : ℕ → Y → Cantor) (y : Y) (t : Cantor) :
    physicalTapeReducesTo (joinList ψ y []) t :=
  Nat.RecursiveIn.zero

def ideal (ψ : ℕ → Y → Cantor) (y : Y) : Set Cantor :=
  {x | ∃ l, physicalTapeReducesTo x (joinList ψ y l)}

def diagonal (ψ : ℕ → Y → Cantor) (f : Cantor → Y) : Set Cantor :=
  {x | x ∈ ideal ψ (f x)}

theorem ideal_countable (ψ : ℕ → Y → Cantor) (y : Y) : (ideal ψ y).Countable := by
  rw [ideal, Set.ofPred_exists]
  exact Set.countable_iUnion fun l => actualTapeReducesTo_countable (joinList ψ y l)

variable {ψ : ℕ → Y → Cantor} {x z : Cantor} {y : Y}

theorem mem_ideal (h : x ∈ Set.range (fun i => ψ i y)) : x ∈ ideal ψ y := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨[i], physicalInterleaveTape_left_reduces (ψ i y) (joinList ψ y [])⟩

theorem ideal_down (h : physicalTapeReducesTo x z) (hz : z ∈ ideal ψ y) :
    x ∈ ideal ψ y := by
  obtain ⟨l, hl⟩ := hz
  exact ⟨l, physicalTapeReducesTo_trans h hl⟩

private theorem joinList_append (ψ : ℕ → Y → Cantor) (y : Y) (l k : List ℕ) :
    physicalTapeReducesTo (joinList ψ y l) (joinList ψ y (l ++ k)) ∧
    physicalTapeReducesTo (joinList ψ y k) (joinList ψ y (l ++ k)) := by
  induction l with
  | nil => exact ⟨joinList_nil_reduces ψ y _, (actualTapeDegreeSame_equivalence.refl _).1⟩
  | cons i l ih =>
    exact ⟨physicalInterleaveTape_fixedBase_mono ih.1,
      physicalTapeReducesTo_trans ih.2
        (physicalInterleaveTape_right_reduces (ψ i y) (joinList ψ y (l ++ k)))⟩

theorem ideal_join (hx : x ∈ ideal ψ y) (hz : z ∈ ideal ψ y) :
    physicalInterleaveTape x z ∈ ideal ψ y := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨k, hk⟩ := hz
  obtain ⟨hl', hk'⟩ := joinList_append ψ y l k
  exact ⟨l ++ k, physicalInterleaveTape_least (physicalTapeReducesTo_trans hl hl')
    (physicalTapeReducesTo_trans hk hk')⟩

/-- Reindexing can depend on the point. Only the set of outputs matters. -/
private theorem ideal_mono {v : Y}
    (h : Set.range (fun i => ψ i y) ⊆ Set.range (fun i => ψ i v)) :
    ideal ψ y ⊆ ideal ψ v := by
  rintro t ⟨l, hl⟩
  have transfer : ∃ k, joinList ψ y l = joinList ψ v k := by
    clear hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons i l ih =>
      obtain ⟨j, hj⟩ := h (Set.mem_range_self i)
      obtain ⟨k, hk⟩ := ih
      exact ⟨j :: k, congrArg₂ physicalInterleaveTape hj.symm hk⟩
  obtain ⟨k, hk⟩ := transfer
  exact ⟨k, hk ▸ hl⟩

theorem ideal_congr {z : Y}
    (h : Set.range (fun i => ψ i y) = Set.range (fun i => ψ i z)) :
    ideal ψ y = ideal ψ z :=
  Set.Subset.antisymm (ideal_mono h.le) (ideal_mono h.ge)

theorem ideal_invariant {F : Y → Y → Prop}
    (hψ : ∀ y z, F y z → Set.range (fun i => ψ i y) = Set.range (fun i => ψ i z))
    {y z : Y} (h : F y z) : ideal ψ y = ideal ψ z :=
  ideal_congr (hψ y z h)

theorem diagonal_invariant {F : Y → Y → Prop} {f : Cantor → Y}
    (hψ : ∀ y z, F y z → Set.range (fun i => ψ i y) = Set.range (fun i => ψ i z))
    (hom : ∀ x z, actualTapeDegreeSame x z → F (f x) (f z))
    (x z : Cantor) (h : actualTapeDegreeSame x z) :
    x ∈ diagonal ψ f ↔ z ∈ diagonal ψ f := by
  change x ∈ ideal ψ (f x) ↔ z ∈ ideal ψ (f z)
  rw [ideal_invariant hψ (hom x z h)]
  exact ⟨ideal_down h.2, ideal_down h.1⟩

variable [MeasurableSpace Y]

theorem joinList_measurable (mψ : ∀ i, Measurable (ψ i)) (l : List ℕ) :
    Measurable (fun y => joinList ψ y l) := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih => exact join_continuous.measurable.comp ((mψ i).prodMk ih)

/-- Use the enumerated program graph for each of the countably many lists. -/
theorem ideal_borel (mψ : ∀ i, Measurable (ψ i)) :
    MeasurableSet {p : Cantor × Y | p.1 ∈ ideal ψ p.2} := by
  change MeasurableSet {p : Cantor × Y | ∃ l, physicalTapeReducesTo p.1 (joinList ψ p.2 l)}
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun l => ?_
  rw [show {p : Cantor × Y | physicalTapeReducesTo p.1 (joinList ψ p.2 l)} =
      {p : Cantor × Y | CompilesTape p.1 (joinList ψ p.2 l)} from
    Set.ext fun p => (compilesTape_iff_actual_recursiveIn p.1 (joinList ψ p.2 l)).symm]
  exact compilesTape_measurable _ _ measurable_fst
    ((joinList_measurable mψ l).comp measurable_snd)

theorem diagonal_borel {f : Cantor → Y} (mψ : ∀ i, Measurable (ψ i)) (mf : Measurable f) :
    MeasurableSet (diagonal ψ f) :=
  (ideal_borel mψ).preimage (measurable_id.prodMk mf)

#print axioms ideal_countable
#print axioms ideal_join
#print axioms diagonal_invariant
#print axioms diagonal_borel

end InvariantsUniversality.InvariantChoice.FiniteSlices
