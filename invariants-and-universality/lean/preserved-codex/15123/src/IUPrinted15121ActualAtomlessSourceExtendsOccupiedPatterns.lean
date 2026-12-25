import IUPrinted15121ActualAllFirstOrderFormulasFromMatchedClopenWitnessPatterns
import IUPrinted15121ActualAtomlessFiniteClopenPartitionsAndNativeCode

open Set TopologicalSpace

namespace InvariantsUniversality.ResidualDetector

noncomputable section

universe u

variable {B C A : Type u} [BooleanAlgebra B] [BooleanAlgebra C] [Finite A]

private def actualTupleCell {V : Type} [Finite V]
    (a : V → BooleanPower B A) (r : V → A) : Clopens (StonePoint B) :=
  ⟨{p | ∀ i, a i p = r i}, by
    have he : {p : StonePoint B | ∀ i, a i p = r i} =
        ⋂ i, {p : StonePoint B | a i p = r i} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [he]
    exact isClopen_iInter_of_finite (fun i => (a i).isLocallyConstant.isClopen_fiber (r i))⟩

private theorem actualClopen_exists_point {X : Type u} [TopologicalSpace X]
    (c : Clopens X) (hc : c ≠ ⊥) : ∃ p : X, p ∈ c := by
  by_contra hn
  apply hc
  apply Clopens.ext
  rw [Clopens.coe_bot]
  exact Set.eq_empty_iff_forall_notMem.2 (fun p hp => hn ⟨p, hp⟩)

/-- Transfer a single actual new witness from an arbitrary target power by
refining the same old occupied cells in the atomless source. No atomlessness
of the target and no assumed closure under refinement are used. -/
theorem actualAtomlessSource_extendsOccupiedPatterns (hAtomless : ∀ c : B, ¬ IsAtom c) :
    ExtendsOccupiedPatterns B C A := by
  classical
  intro V _ a b hMatch x
  let O := {r : V → A // r ∈ occupiedTuplePatterns a}
  let cell (r : O) := actualTupleCell a r.val
  let labels (r : O) : Finset A :=
    (Set.toFinite {z : A | ∃ p : StonePoint C, (fun i => b i p) = r.val ∧ x p = z}).toFinset
  have hLabels (r : O) (z : A) :
      z ∈ labels r ↔ ∃ p : StonePoint C, (fun i => b i p) = r.val ∧ x p = z :=
    Set.Finite.mem_toFinset _
  have hClopen (c : Clopens (StonePoint B)) : ¬ IsAtom c := by
    intro hc
    let E : B ≃o Clopens (StonePoint B) := StonePoint.canonicalClopenOrderIso
    exact hAtomless (E.symm c) ((E.symm.isAtom_iff c).2 hc)
  have hChoose (r : O) :
      ∃ p : A → Clopens (StonePoint B), (∀ z ∈ labels r, p z ≠ ⊥) ∧
        (∀ z ∈ labels r, ∀ w ∈ labels r, z ≠ w → Disjoint (p z) (p w)) ∧
        (labels r).sup p = cell r ∧
        ∃ code : LocallyConstant {p : StonePoint B // p ∈ cell r} {z : A // z ∈ labels r},
          ∀ (p₀ : {p : StonePoint B // p ∈ cell r}) (z : {z : A // z ∈ labels r}),
            code p₀ = z ↔ p₀.val ∈ p z.val := by
    obtain ⟨p, hp⟩ := r.property
    have hpCell : p ∈ cell r := fun i => congrFun hp i
    have hNonzero : cell r ≠ ⊥ := by
      intro he
      have hn : p ∈ (⊥ : Clopens (StonePoint B)) := he ▸ hpCell
      exact hn
    have hr : r.val ∈ occupiedTuplePatterns b := by
      rw [← hMatch]
      exact r.property
    obtain ⟨q, hq⟩ := hr
    have hNonempty : (labels r).Nonempty := ⟨x q, (hLabels r (x q)).2 ⟨q, hq, rfl⟩⟩
    exact actualAtomlessClopen_partition_and_code hClopen (cell r) hNonzero (labels r) hNonempty
  choose pieces hPieces using hChoose
  have hLocal (r : O) :
      ∃ code : LocallyConstant {p : StonePoint B // p ∈ cell r} {z : A // z ∈ labels r},
        ∀ (p : {p : StonePoint B // p ∈ cell r}) (z : {z : A // z ∈ labels r}),
          code p = z ↔ p.val ∈ pieces r z.val :=
    (hPieces r).2.2.2
  choose code hCode using hLocal
  have hPartCell (r : O) {z : A} (hz : z ∈ labels r) : pieces r z ≤ cell r := by
    rw [← (hPieces r).2.2.1]
    exact Finset.le_sup hz
  let old (p : StonePoint B) : O := ⟨fun i => a i p, Set.mem_range_self p⟩
  let value (p : StonePoint B) : A := (code (old p) ⟨p, fun _ => rfl⟩).val
  have value_mem (p : StonePoint B) : value p ∈ labels (old p) :=
    (code (old p) ⟨p, fun _ => rfl⟩).property
  have hValue (r : O) (p : StonePoint B) (hp : p ∈ cell r) (z : A) (hz : z ∈ labels r) :
      value p = z ↔ p ∈ pieces r z := by
    have he : old p = r := Subtype.ext (funext hp)
    subst r
    have h := hCode (old p) ⟨p, hp⟩ ⟨z, hz⟩
    constructor
    · intro hv
      exact h.mp (Subtype.ext hv)
    · intro hv
      exact congrArg Subtype.val (h.mpr hv)
  have value_locallyConstant : IsLocallyConstant value := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro z
    have he : value ⁻¹' {z} = ⋃ r : O, ⋃ _ : z ∈ labels r, (pieces r z : Set (StonePoint B)) := by
      ext p
      constructor
      · intro hp
        change value p = z at hp
        have hz : z ∈ labels (old p) := hp ▸ value_mem p
        exact Set.mem_iUnion.mpr ⟨old p, Set.mem_iUnion.mpr
          ⟨hz, (hValue (old p) p (fun _ => rfl) z hz).1 hp⟩⟩
      · intro hm
        obtain ⟨r, h⟩ := Set.mem_iUnion.mp hm
        obtain ⟨hz, hp⟩ := Set.mem_iUnion.mp h
        exact (hValue r p (hPartCell r hz hp) z hz).2 hp
    rw [he]
    exact isOpen_iUnion (fun r => isOpen_iUnion (fun _ => (pieces r z).isOpen))
  let y : BooleanPower B A := ⟨value, value_locallyConstant⟩
  refine ⟨y, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, hval⟩ := (hLabels (old p) (value p)).1 (value_mem p)
    refine ⟨q, funext ?_⟩
    intro i
    cases i with
    | inl i => exact congrFun hq i
    | inr _ => exact hval
  · rintro _ ⟨q, rfl⟩
    have hr : (fun i => b i q) ∈ occupiedTuplePatterns a := by
      rw [hMatch]
      exact ⟨q, rfl⟩
    let r : O := ⟨fun i => b i q, hr⟩
    have hz : x q ∈ labels r := (hLabels r (x q)).2 ⟨q, rfl, rfl⟩
    obtain ⟨p, hp⟩ := actualClopen_exists_point (pieces r (x q)) ((hPieces r).1 (x q) hz)
    have hpCell : p ∈ cell r := hPartCell r hz hp
    refine ⟨p, funext ?_⟩
    intro i
    cases i with
    | inl i => exact hpCell i
    | inr _ => exact (hValue r p hpCell (x q) hz).2 hp

#print axioms actualAtomlessSource_extendsOccupiedPatterns

end
end InvariantsUniversality.ResidualDetector
