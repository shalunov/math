import FirstJump.Minima.Sections

/-! Van Lambalgen's theorem for the book's interleaved join in both orders. -/
open Set MeasureTheory Encodable
open Filter hiding join
open scoped ENNReal Classical Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_split split_measurePreserving)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum RR.Transport RR.Binary
namespace FirstJump.Minima
noncomputable section
local notation "R" => ActualTotalRecursiveIn
variable {x y z m : Tape} {K : Set Tape}

open RR.Universal

def PairRandom (y x z : Tape) :=
  ∀ P : Record → ℕ → Prop, Test P →
    (∀ i, (fairHaar.prod fairHaar) (rectangle P y i) ≤ fairTestBudget i) →
    ∃ i, (x,z) ∉ rectangle P y i

theorem pair_of_random (r : MartinLofRelative y x) (s : MartinLofRelative (join (y,x)) z) :
    PairRandom y x z := fun _ h b => pass_rectangle h b r s

def weave (X : Record) : Record :=
  {p | Nat.pair (p.unpair.1 % 2) (Nat.pair (p.unpair.1 / 2) p.unpair.2) ∈ X}

theorem weave_op : Operator weave :=
  test_mem (fun _ => .pair (.comp (.modConst (by decide)) .left)
    (.pair (.comp (.divideConst (by decide)) .left) .right))

@[simp] theorem weave_columns (x z : Tape) :
    weave (columns (graph x) (graph z)) = graph (join (x,z)) := by
  ext p
  by_cases h : p.unpair.1 % 2 = 0
  · simp [weave,h,graph,join,tapeNat]
  have u : p.unpair.1 % 2 = 1 := by omega
  simp [weave,u,graph,join,tapeNat]

def componentGraph (i : ℕ) (X : Record) : Record :=
  {p | Nat.pair (2*p.unpair.1 + i) p.unpair.2 ∈ X}

theorem componentGraph_op (i : ℕ) : Operator (componentGraph i) :=
  test_mem (fun _ => .pair (.sum (product (.const 2) .left) (.const i)) .right)

theorem componentGraph_zero (x : Tape) : componentGraph 0 (graph x) = graph (split x).1 := by
  ext p
  simp [componentGraph,graph,split,tapeNat]

theorem componentGraph_one (x : Tape) : componentGraph 1 (graph x) = graph (split x).2 := by
  ext p
  simp [componentGraph,graph,split,tapeNat]

def perm (X : Record) := columns (columns (proj 0 (proj 0 X)) (proj 1 X)) (proj 1 (proj 0 X))

theorem perm_op : Operator perm :=
  columns_op (columns_op ((proj_op 0).comp (proj_op 0)) (proj_op 1)) ((proj_op 1).comp (proj_op 0))

theorem PairRandom.swap (h : PairRandom y x z) : PairRandom y z x := by
  intro P t b
  have u : Test (fun X => P (perm X)) :=
    Operator.comp (F:=fun X => {i | P X i}) t perm_op
  have eq (n : ℕ) : rectangle (fun X => P (perm X)) y n = Prod.swap ⁻¹' rectangle P y n := by
    ext p
    simp only [rectangle,mem_ofPred_eq,mem_preimage,pairInput,perm,left,right,Prod.fst_swap,Prod.snd_swap]
  have v (n : ℕ) : (fairHaar.prod fairHaar) (rectangle (fun X => P (perm X)) y n) ≤
      fairTestBudget n := by
    rw [eq,Measure.measurePreserving_swap.measure_preimage (rectangle_open t y n).measurableSet.nullMeasurableSet]
    exact b n
  obtain ⟨i,hi⟩ := h _ u v
  rw [eq] at hi
  exact ⟨i,hi⟩

theorem PairRandom.second (h : PairRandom y x z) : MartinLofRelative (join (y,x)) z := by
  let P := fun X : Record => raw (columns (weave (proj 0 X)) (proj 1 X))
  have t : Test P :=
    Operator.comp (F:=fun X => {i | raw X i}) raw_test
      (columns_op (weave_op.comp (proj_op 0)) (proj_op 1))
  have eq (a b : Tape) (i : ℕ) : (a,b) ∈ rectangle P y i ↔ b ∈ level (join (y,a)) i := by
    simp only [rectangle,mem_ofPred_eq,P,pairInput,left,right,weave_columns,raw_exact]
  have b (i : ℕ) : (fairHaar.prod fairHaar) (rectangle P y i) ≤ fairTestBudget i := by
    rw [Measure.prod_apply (rectangle_open t y i).measurableSet]
    refine (lintegral_mono (g:=fun _ => fairTestBudget i) ?_).trans (by simp)
    intro a
    exact (measure_mono (fun b hb => (eq a b i).mp hb)).trans (level_mass _ _)
  obtain ⟨i,hi⟩ := h _ t b
  exact avoid (m:=i) fun g => hi ((eq _ _ _).mpr g)

theorem PairRandom.first (h : PairRandom y x z) : MartinLofRelative y x :=
  fun f hf => h.swap.second f (recursive_oracle_mono (join_projects _ _).1 hf)

def splitInputs (X : Record) :=
  columns (columns (proj 0 X) (componentGraph 0 (proj 1 X))) (componentGraph 1 (proj 1 X))

theorem splitInputs_op : Operator splitInputs :=
  columns_op (columns_op (proj_op 0) ((componentGraph_op 0).comp (proj_op 1)))
    ((componentGraph_op 1).comp (proj_op 1))

theorem pair_of_join (h : MartinLofRelative y (join (x,z))) : PairRandom y x z := by
  intro P t b
  have u : Test (fun X => P (splitInputs X)) :=
    Operator.comp (F:=fun X => {i | P X i}) t splitInputs_op
  have eq (i : ℕ) :
      RR.Mass.event (fun X => P (splitInputs X)) (graph y) i = split ⁻¹' rectangle P y i := by
    ext w
    simp only [RR.Mass.event,mem_ofPred_eq,splitInputs,left,right,componentGraph_zero,
      componentGraph_one,mem_preimage,rectangle,pairInput]
  have v (i : ℕ) : fairHaar (RR.Mass.event (fun X => P (splitInputs X)) (graph y) i) ≤
      fairTestBudget i := by
    rw [eq,split_measurePreserving.measure_preimage (rectangle_open t y i).measurableSet.nullMeasurableSet]
    exact b i
  obtain ⟨i,hi⟩ := (event_uniform u (graph_ce y)).misses v h
  rw [eq,mem_preimage,split_join] at hi
  exact ⟨i,hi⟩

theorem PairRandom.join_random (h : PairRandom y x z) : MartinLofRelative y (join (x,z)) := by
  let P := fun X : Record => raw (columns (proj 0 (proj 0 X))
    (weave (columns (proj 1 (proj 0 X)) (proj 1 X))))
  have t : Test P :=
    Operator.comp (F:=fun X => {i | raw X i}) raw_test
      (columns_op ((proj_op 0).comp (proj_op 0))
        (weave_op.comp (columns_op ((proj_op 1).comp (proj_op 0)) (proj_op 1))))
  have eq (a b : Tape) (i : ℕ) : (a,b) ∈ rectangle P y i ↔ join (a,b) ∈ level y i := by
    simp only [rectangle,mem_ofPred_eq,P,pairInput,left,right,weave_columns,raw_exact]
  have b (i : ℕ) : (fairHaar.prod fairHaar) (rectangle P y i) ≤ fairTestBudget i := by
    change InvariantsUniversality.Chapter8.ClassHitTests.fairPair (rectangle P y i) ≤ _
    rw [← split_measurePreserving.measure_preimage (rectangle_open t y i).measurableSet.nullMeasurableSet]
    refine (measure_mono ?_).trans (level_mass y i)
    intro w hw
    have g := (eq (split w).1 (split w).2 i).mp hw
    rwa [Prod.mk.eta,join_split] at g
  obtain ⟨i,hi⟩ := h _ t b
  exact avoid (m:=i) fun g => hi ((eq _ _ _).mpr g)

theorem vanLambalgen :
    MartinLofRelative y (join (x,z)) ↔
      MartinLofRelative y x ∧ MartinLofRelative (join (y,x)) z :=
  ⟨fun h => ⟨(pair_of_join h).first,(pair_of_join h).second⟩,
    fun h => (pair_of_random h.1 h.2).join_random⟩

theorem vanLambalgen_rev :
    MartinLofRelative y (join (x,z)) ↔
      MartinLofRelative y z ∧ MartinLofRelative (join (y,z)) x :=
  ⟨fun h => ⟨(pair_of_join h).swap.first,(pair_of_join h).swap.second⟩,
    fun h => (pair_of_random h.1 h.2).swap.join_random⟩

theorem swap_random (r : MartinLofRelative y x) (s : MartinLofRelative (join (y,x)) z) :
    MartinLofRelative (join (y,z)) x :=
  (pair_of_random r s).swap.second

theorem ae_random (r : MartinLofRelative y x) :
    ∀ᵐ z ∂fairHaar, MartinLofRelative (join (y,z)) x :=
  (martinLofRelative_conull (join (y,x))).mono fun _ s => swap_random r s

end
end FirstJump.Minima
