import IU1853StrongTreeReader

open Set Function MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation

/-- On arbitrary subsets of the binary tree, the address relation is
Borel. The minimality checks exclude selected nodes at strict prefixes. -/
theorem measurableSet_strongRead (w y : BinNode) :
    MeasurableSet {a : BinNode → Bool | strongRead a w y} := by
  have hbit (z : BinNode) : MeasurableSet {a : BinNode → Bool | a z = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply z)
  induction w generalizing y with
  | nil =>
    simp only [strongRead,ofPred_and,ofPred_forall]
    refine (hbit y).inter (MeasurableSet.iInter fun z =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
    exact (hbit z).compl
  | cons i w ih =>
    simp only [strongRead,ofPred_and,ofPred_exists,ofPred_forall]
    refine (hbit y).inter (MeasurableSet.iUnion fun p =>
      (ih p).inter ((MeasurableSet.const _).inter ?_))
    refine MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    exact (hbit z).compl

/-- Read the tooth set of the standard comb from the selected nodes. -/
noncomputable def readStrongTeeth (a : BinNode → Bool) (y : BinNode) : Bool := by
  classical
  exact decide (∃ n, strongRead a (standardTooth n).reverse y)

theorem measurable_readStrongTeeth : Measurable readStrongTeeth := by
  classical
  apply measurable_pi_lambda
  intro y
  have hm : MeasurableSet {a : BinNode → Bool | ∃ n, strongRead a (standardTooth n).reverse y} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_strongRead _ _
  have he : (fun a => readStrongTeeth a y) =
      fun a => if ∃ n, strongRead a (standardTooth n).reverse y then true else false := by
    funext a
    by_cases h : ∃ n, strongRead a (standardTooth n).reverse y <;> simp [readStrongTeeth,h]
  rw [he]
  exact Measurable.ite hm measurable_const measurable_const

theorem bitSubset_readStrongTeeth {φ : BinNode → BinNode} (hφ : StrongBinary φ) :
    bitSubset (readStrongTeeth (strongTreeBits φ)) = range (φ ∘ standardTooth) := by
  classical
  ext y
  simp only [bitSubset,mem_setOf_eq,readStrongTeeth,decide_eq_true_eq,
    strongRead_iff hφ,List.reverse_reverse,mem_range,Function.comp_apply]

#print axioms measurableSet_strongRead
#print axioms measurable_readStrongTeeth
#print axioms bitSubset_readStrongTeeth

end InvariantsUniversality.Return.CountableSeparation
