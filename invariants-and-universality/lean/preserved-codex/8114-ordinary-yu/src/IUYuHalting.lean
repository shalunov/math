import IUYuRelativeGameOn871

open Set MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness (tapeNat_continuous)

namespace InvariantsUniversality.Chapter8.YuRawCone8114

/-- Replace every query to the input oracle by a call to the given reader. -/
def substOracle (c reader : Expr) : Expr :=
  match c with
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => reader
  | .pair a b => .pair (substOracle a reader) (substOracle b reader)
  | .comp a b => .comp (substOracle a reader) (substOracle b reader)
  | .prim a b => .prim (substOracle a reader) (substOracle b reader)
  | .mu a => .mu (substOracle a reader)

theorem denote_substOracle {x y : Tape} (c reader : Expr)
    (hr : denote (tapeNat y) reader = physicalTapeOracle x) :
    denote (tapeNat y) (substOracle c reader) = denote (tapeNat x) c := by
  induction c with
  | zero | succ | left | right => rfl
  | oracle => exact hr
  | pair _ _ ha hb | comp _ _ ha hb | prim _ _ ha hb =>
    simp only [substOracle, denote, ha, hb]
    rfl
  | mu _ ha =>
    simp only [substOracle, denote, ha]
    rfl

/-- The empty stack reads the oracle. Prepending a program replaces
the deepest oracle in the remaining stack by that program. -/
def stack : ℕ → Expr
  | 0 => .oracle
  | n+1 => substOracle (stack n.unpair.2) (exprAt n.unpair.1)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

theorem stack_push (e k : ℕ) :
    stack (Nat.pair e k + 1) = substOracle (stack k) (exprAt e) := by
  rw [stack, Nat.unpair_pair]

theorem stack_single (e : ℕ) : stack (Nat.pair e 0 + 1) = exprAt e := by
  rw [stack_push, stack]
  rfl

/-- The bit indexed by a program stack and input is the domain
predicate of its partial evaluation, with no totality precondition. -/
noncomputable def jumpTape (x : Tape) : Tape := by
  classical
  exact fun k => decide (∃ a, Evaluates (tapeNat x) (stack k.unpair.1) k.unpair.2 a)

theorem jumpTape_spec (x : Tape) (k : ℕ) :
    jumpTape x k = true ↔ ∃ a, Evaluates (tapeNat x) (stack k.unpair.1) k.unpair.2 a := by
  classical
  rw [jumpTape, decide_eq_true_eq]

theorem jumpTape_domain (x : Tape) (k : ℕ) :
    jumpTape x k = true ↔ (denote (tapeNat x) (stack k.unpair.1) k.unpair.2).Dom := by
  simp only [jumpTape_spec, evaluates_denote, Part.dom_iff_mem]

/-- Ordinary expression indices embed in the stack numbering by a
single computable translation, uniformly in the oracle. -/
def stackQuery (k : ℕ) : ℕ := Nat.pair (Nat.pair k.unpair.1 0 + 1) k.unpair.2

theorem stackQuery_recursive (O : Set (ℕ →. ℕ)) :
    ActualTotalRecursiveIn O stackQuery :=
  .pair (.comp .succ (.pair .left .zero)) .right

theorem jumpTape_index (x : Tape) (e i : ℕ) :
    jumpTape x (stackQuery (Nat.pair e i)) = true ↔
      ∃ a, Evaluates (tapeNat x) (exprAt e) i a := by
  rw [jumpTape_spec, stackQuery, Nat.unpair_pair, Nat.unpair_pair, stack_single]

theorem jumpTape_universal (x : Tape) {g : ℕ →. ℕ} (hg : Nat.RecursiveIn (tapeOracle x) g) :
    ∃ e : ℕ, ∀ i, jumpTape x (stackQuery (Nat.pair e i)) = true ↔ (g i).Dom := by
  obtain ⟨e,he⟩ := (tape_evaluator_exact x g).mp hg
  refine ⟨e, fun i => ?_⟩
  simp only [jumpTape_index, he, Part.dom_iff_mem]

theorem measurable_jumpTape : Measurable jumpTape := by
  apply Measurable.of_eval
  intro k
  have ht : MeasurableSet {x | jumpTape x k = true} := by
    simp only [jumpTape_spec, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun a =>
      (evaluates_borel _ _ a).preimage tapeNat_continuous.measurable
  apply measurable_to_countable'
  intro v
  change MeasurableSet {x | jumpTape x k = v}
  cases v with
  | true => exact ht
  | false => simpa only [Set.compl_ofPred, Bool.not_eq_true] using ht.compl

/-- The reader index is fixed by a reduction of x to y. Inserting it
in a halting query requires only pairing and successor. -/
def prependQuery (e k : ℕ) : ℕ := Nat.pair (Nat.pair e k.unpair.1 + 1) k.unpair.2

theorem prependQuery_recursive (O : Set (ℕ →. ℕ)) (e : ℕ) :
    ActualTotalRecursiveIn O (prependQuery e) :=
  .pair (.comp .succ (.pair (.const e) .left)) .right

theorem jumpTape_mono {x y : Tape} (h : physicalTapeReducesTo x y) :
    physicalTapeReducesTo (jumpTape x) (jumpTape y) := by
  obtain ⟨reader, hr⟩ := recursiveIn_denoted (tapeNat y) (f := physicalTapeOracle x) h
  have he : tapeNat (jumpTape x) = tapeNat (jumpTape y) ∘ prependQuery (exprIndex reader) := by
    funext k
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    rw [jumpTape_domain, jumpTape_domain, prependQuery, Nat.unpair_pair,
      stack_push, exprAt_index, denote_substOracle _ _ hr]
  change ActualTotalRecursiveIn (tapeOracle (jumpTape y)) (tapeNat (jumpTape x))
  rw [he]
  exact .comp (ActualTuringLe.refl _) (prependQuery_recursive _ _)

private def queryZero : Expr := .mu (.comp .oracle .left)

private theorem queryZero_spec (x : Tape) (i : ℕ) :
    (∃ a, Evaluates (tapeNat x) queryZero i a) ↔ x i = false := by
  have ht (j : ℕ) :
      Evaluates (tapeNat x) (.comp .oracle .left) (Nat.pair i j) 0 ↔ x i = false := by
    simp only [evaluates_denote, denote, Nat.unpair_pair, Bind.bind, Part.bind_some,
      Part.mem_some_iff, tapeNat]
    cases x i <;> decide
  constructor
  · rintro ⟨a,h⟩
    exact (ht a).mp (evaluates_mu.mp h).1
  · exact fun h => ⟨0, evaluates_mu.mpr ⟨(ht 0).mpr h,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩⟩

theorem le_jumpTape (x : Tape) : physicalTapeReducesTo x (jumpTape x) := by
  let k := exprIndex queryZero
  let q := fun i => stackQuery (Nat.pair k i)
  have hq : ActualTotalRecursiveIn (tapeOracle (jumpTape x)) q :=
    .comp (stackQuery_recursive _) (.pair (.const k) .id)
  have hj : ActualTotalRecursiveIn (tapeOracle (jumpTape x)) (tapeNat (jumpTape x)) :=
    ActualTuringLe.refl _
  have he : tapeNat x = fun i => 1 - tapeNat (jumpTape x) (q i) := by
    funext i
    have hz : jumpTape x (q i) = true ↔ x i = false := by
      rw [show q i = stackQuery (Nat.pair (exprIndex queryZero) i) from rfl,
        jumpTape_index, exprAt_index, queryZero_spec]
    unfold tapeNat
    have hd : jumpTape x (q i) = !(x i) := Bool.eq_iff_iff.mpr (by simpa using hz)
    rw [hd]
    cases x i <;> rfl
  change ActualTotalRecursiveIn (tapeOracle (jumpTape x)) (tapeNat x)
  rw [he]
  exact .diff (.const 1) (.comp hj hq)

end InvariantsUniversality.Chapter8.YuRawCone8114
