import IUYuOrbitCover
import IUYuStatements

open Set MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_open rawXor rawXor_translate_to)
open InvariantsUniversality.Chapter8.DegreeObstructions (actual_turing_finite_flip)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness (MartinLofRelative)

namespace InvariantsUniversality.Chapter8.YuRawCone8114

universe u

/-- The closed body of the tree requiring every initial word to be marked. -/
def treeBody (t : Tape) : Set Tape :=
  {y | ∀ n, t (Encodable.encode (tapePrefix y n)) = true}

theorem treeBody_closed_graph :
    IsClosed {p : Tape × Tape | p.2 ∈ treeBody p.1} := by
  have eq : {p : Tape × Tape | p.2 ∈ treeBody p.1} =
      ⋂ w : Word, {p : Tape × Tape | p.1 (Encodable.encode w) = true} ∪
        {p : Tape × Tape | p.2 ∉ rawCylinder w} := by
    ext p
    constructor
    · intro h
      refine mem_iInter.mpr fun w => ?_
      by_cases hw : p.2 ∈ rawCylinder w
      · left
        have hn := h w.length
        change tapePrefix p.2 w.length = w at hw
        rw [hw] at hn
        exact hn
      exact Or.inr hw
    · intro hp n
      rcases mem_iInter.mp hp (tapePrefix p.2 n) with h | h
      · exact h
      exact (h (by simp [rawCylinder])).elim
  rw [eq]
  apply isClosed_iInter
  intro w
  have ev : Continuous (fun p : Tape × Tape => p.1 (Encodable.encode w)) :=
    (continuous_apply (Encodable.encode w)).comp continuous_fst
  exact ((isClosed_singleton (x := true)).preimage ev).union
    ((rawCylinder_open w).isClosed_compl.preimage continuous_snd)

theorem treeBody_compact (t : Tape) : IsCompact (treeBody t) :=
  (treeBody_closed_graph.preimage
    (show Continuous (Prod.mk t : Tape → Tape × Tape) from
      continuous_const.prodMk continuous_id)).isCompact

/-- The uniform compact approximation input for arbitrary positive sections. -/
def PositiveTreeCodes : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (P : Set (X × Tape)),
    MeasurableSet P → (∀ x, 0 < fairHaar (Prod.mk x ⁻¹' P)) →
    ∃ h : X → Tape, Measurable h ∧
      ∀ x, 0 < fairHaar (treeBody (h x)) ∧ treeBody (h x) ⊆ Prod.mk x ⁻¹' P

/-- The relative tail recurrence input for an actual positive tree. -/
def PositiveTreeTail : Prop :=
  ∀ t b r : Tape, physicalTapeReducesTo t b → 0 < fairHaar (treeBody t) →
    MartinLofRelative b r → ∃ n : ℕ, (fun i => r (i+n)) ∈ treeBody t

private theorem tape_reindex_le (r : Tape) {f : ℕ → ℕ}
    (hf : ActualTotalRecursiveIn {physicalTapeOracle r} f) :
    physicalTapeReducesTo (fun i => r (f i)) r := by
  have hr : ActualTotalRecursiveIn {physicalTapeOracle r} (fun k => (r k).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  exact ActualTotalRecursiveIn.comp hr hf

/-- Dropping a fixed number of bits preserves the actual degree. The padded
inverse differs from the initial tape only within the dropped prefix. -/
theorem finiteTail_degree (r : Tape) (n : ℕ) :
    actualTapeDegreeSame (fun i => r (i+n)) r := by
  let tail : Tape := fun i => r (i+n)
  let pad : Tape := fun i => tail (i-n)
  have ht : physicalTapeReducesTo tail r :=
    tape_reindex_le r (ActualTotalRecursiveIn.sum ActualTotalRecursiveIn.id
      (ActualTotalRecursiveIn.const n))
  have hp : physicalTapeReducesTo pad tail :=
    tape_reindex_le tail (ActualTotalRecursiveIn.diff ActualTotalRecursiveIn.id
      (ActualTotalRecursiveIn.const n))
  have fin : ∃ k, ∀ i ≥ k, rawXor pad r i = false := by
    refine ⟨n, fun i hi => ?_⟩
    simp only [rawXor, pad, tail, Nat.sub_add_cancel hi]
    cases r i <;> rfl
  have hr := actual_turing_finite_flip pad (rawXor pad r) fin
  rw [rawXor_translate_to] at hr
  exact ⟨ht, physicalTapeReducesTo_trans hr hp⟩

/-- The least successful tail is Borel when success holds at every point. -/
theorem firstTreeTail {X : Type*} [MeasurableSpace X] {h r : X → Tape}
    (hh : Measurable h) (hr : Measurable r)
    (hex : ∀ x, ∃ n : ℕ, (fun i => r x (i+n)) ∈ treeBody (h x)) :
    ∃ k : X → ℕ, Measurable k ∧
      Measurable (fun x i => r x (i + k x)) ∧
      ∀ x, (fun i => r x (i + k x)) ∈ treeBody (h x) ∧
        (∀ j < k x, (fun i => r x (i+j)) ∉ treeBody (h x)) ∧
        actualTapeDegreeSame (fun i => r x (i + k x)) (r x) := by
  classical
  have ht (n : ℕ) : Measurable (fun x i => r x (i+n)) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (i+n)).comp hr
  have hs (n : ℕ) : MeasurableSet {x | (fun i => r x (i+n)) ∈ treeBody (h x)} :=
    treeBody_closed_graph.measurableSet.preimage (hh.prodMk (ht n))
  refine ⟨fun x => Nat.find (hex x), measurable_find hex hs, ?_, ?_⟩
  · exact Measurable.find (f := fun n x i => r x (i + n))
      (p := fun n x => (fun i => r x (i+n)) ∈ treeBody (h x)) ht hs hex
  exact fun x => ⟨Nat.find_spec (hex x), fun _ hj => Nat.find_min (hex x) hj,
    finiteTail_degree (r x) _⟩

theorem Y_implies_U_of_tree_inputs
    (codes : PositiveTreeCodes.{u}) (recurrence : PositiveTreeTail) :
    Y → U.{u} := by
  rintro ⟨g, mg, dg, rg⟩ X _ _ E he me hc P mp hp
  obtain ⟨h, mh, kh⟩ := codes X P mp hp
  obtain ⟨H, mH, extract, inv⟩ := orbitTape_cover he me hc mh
  have hit (x : X) : ∃ n : ℕ, (fun i => g (H x) (i+n)) ∈ treeBody (h x) :=
    recurrence (h x) (H x) (g (H x)) (extract x) (kh x).1 (rg (H x))
  obtain ⟨k, _, mv, hv⟩ := firstTreeTail mh (mg.comp mH) hit
  refine ⟨fun x i => g (H x) (i + k x), mv, fun x => (kh x).2 (hv x).1, ?_⟩
  intro x y hxy
  have eqv := actualTapeDegreeSame_equivalence
  exact eqv.trans (hv x).2.2 (eqv.trans (dg _ _ (inv x y hxy)) (eqv.symm (hv y).2.2))

end InvariantsUniversality.Chapter8.YuRawCone8114
