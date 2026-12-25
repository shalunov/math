import Manthe.Joins
import FreeTwo

open Function Part
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
/-- Exact agreement with the pinned oracle-computability calculus,
including partiality and unbounded minimization. The only permitted
oracle is the specified real p. -/
theorem recursiveIn_compile_exact (p : Baire) {f : ℕ →. ℕ} :
    Nat.RecursiveIn (oracleSet p) f ↔ ∃ c : Expr, ∀ i a, Evaluates p c i a ↔ a∈f i := by
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := recursiveIn_denoted p h
    exact ⟨c,evaluates_denote p c⟩
  · rintro ⟨c,h⟩
    have heq : denote p c=f := funext fun i => Part.ext fun a => ((evaluates_denote p c i a).symm.trans (h i a))
    exact heq ▸ denote_recursiveIn p c

#print axioms recursiveIn_compile_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

/-- The last one marks the end. The payload is immediately before it. -/
def columnWord (w : List Bool) (b : Bool) (t : ℕ) : Bool :=
  if h : t < w.length then w[t] else if t = w.length then b else decide (t = w.length+1)

def jumpCode (w : PrefixName) (r : Tape) (k : ℕ) : Bool :=
  columnWord (w k.unpair.1) (r k.unpair.1) k.unpair.2

theorem jumpCode_reads (w : PrefixName) (r : Tape) (n t : ℕ) :
    jumpCode w r (Nat.pair n t) = columnWord (w n) (r n) t := by
  simp only [jumpCode, Nat.unpair_pair]

theorem columnWord_mask (x : Tape) (N t : ℕ) (ht : t < N) (b : Bool) :
    columnWord (List.ofFn (fun i : Fin N => x i.val)) b t = x t := by
  simp [columnWord, ht]

section
open ActualTotalRecursiveIn

theorem jumpTest (x : Tape) (p : ℕ → ℕ → Bool)
    (hp : ActualTotalRecursiveIn {physicalTapeOracle x}
      (fun a => 1 - (p a.unpair.1 a.unpair.2).toNat)) :
    ∃ d : Tape, physicalTapeReducesTo d (exactNativeJump x) ∧
       ∀ i, d i = true ↔ ∃ n, p i n = true := by
  have hr := Nat.RecursiveIn.rfind hp
  obtain ⟨c,hc⟩ := recursiveIn_denoted (fun n => (x n).toNat) hr
  refine ⟨fun i => exactNativeJump x (Nat.pair (exprIndex c) i), ?_, ?_⟩
  · let O := ({physicalTapeOracle (exactNativeJump x)} : Set (ℕ →. ℕ))
    have ht : ActualTotalRecursiveIn O (fun k => (exactNativeJump x k).toNat) :=
      Nat.RecursiveIn.oracle _ rfl
    exact comp ht (pair (const _) ActualTotalRecursiveIn.id)
  · intro i
    rw [exactNativeJump_readRawIndex, Nat.unpair_pair, exprAt_index, hc]
    have h (n : ℕ) :
        (fun m : ℕ => decide (m = 0)) <$>
          Part.some (1-(p (Nat.pair i n).unpair.1 (Nat.pair i n).unpair.2).toNat) =
          Part.some (p i n) := by
      rw [Nat.unpair_pair]
      cases p i n <;> rfl
    simp only [h]
    constructor
    · rintro ⟨j,he,_⟩
      exact ⟨j,(Part.mem_some_iff.mp he).symm⟩
    · rintro ⟨j,hj⟩
      exact ⟨j,Part.mem_some_iff.mpr hj.symm, fun {_} _ => trivial⟩

theorem physicalTapeReducesTo_exactNativeJump (x : Tape) :
    physicalTapeReducesTo x (exactNativeJump x) := by
  have h : ActualTotalRecursiveIn {physicalTapeOracle x} (fun n => (x n).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  obtain ⟨d,hd,he⟩ := jumpTest x (fun i _ => x i) (diff (const 1) (comp h left))
  have hdx : d = x := by
    funext n
    exact Bool.eq_iff_iff.mpr (by simpa using he n)
  exact hdx ▸ hd

theorem jumpCode_lengths (w : PrefixName) (r : Tape) :
    ActualTotalRecursiveIn {physicalTapeOracle (exactNativeJump (jumpCode w r))}
      (fun n => (w n).length) := by
  let x := jumpCode w r
  have h : ActualTotalRecursiveIn {physicalTapeOracle x} (fun n => (x n).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  let test (a j : ℕ) := x (Nat.pair a.unpair.1 (a.unpair.2 + 2 + j))
  obtain ⟨d,hd,he⟩ := jumpTest x test (diff (const 1)
    (comp h (pair (comp left left) (sum (sum (comp right left) (const 2)) right))))
  have hlt (i t : ℕ) : d (Nat.pair i t) = true ↔ t < (w i).length := by
    rw [he]
    simp only [test, Nat.unpair_pair, x, jumpCode_reads]
    constructor
    · rintro ⟨j,hj⟩
      by_contra hge
      simp [columnWord, show ¬ t+2+j < (w i).length by omega,
        show t+2+j ≠ (w i).length by omega, show t+2+j ≠ (w i).length+1 by omega] at hj
    · intro ht
      refine ⟨(w i).length - (t+1),?_⟩
      rw [show t+2+((w i).length - (t+1)) = (w i).length+1 by omega]
      simp [columnWord]
  apply nativeRecursiveIn_pointwise_eq (Nat.RecursiveIn.rfind hd)
  intro i
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  constructor
  · have hd0 : d (Nat.pair i (w i).length) = false := by
      exact Bool.eq_false_iff.mpr (fun h1 => Nat.lt_irrefl _ ((hlt _ _).mp h1))
    simp [physicalTapeOracle,hd0]
  · intro j hj
    simp [physicalTapeOracle,(hlt i j).mpr hj]

theorem literal_jumpCode_payload_from_same_length (w : PrefixName) (r : Tape) :
    physicalTapeReducesTo r (exactNativeJump (jumpCode w r)) := by
  have h := physicalTapeReducesTo_exactNativeJump (jumpCode w r)
  have h' : ActualTotalRecursiveIn {physicalTapeOracle (exactNativeJump (jumpCode w r))}
      (fun n => (jumpCode w r n).toNat) := h
  apply nativeRecursiveIn_pointwise_eq
    (comp h' (pair ActualTotalRecursiveIn.id (jumpCode_lengths w r)))
  intro n
  simp [physicalTapeOracle,jumpCode_reads,columnWord]

end

def neighborSlot (n : ℕ) : Fin 4 := ⟨n%4, Nat.mod_lt _ (by decide)⟩

theorem child_address_decreases {k n : ℕ} (h : k.unpair.1 = n+1) : n / 4 < k := by
  have h' := Nat.unpair_left_le k
  omega

variable {P : Type*}

def recursiveJumpTape (seed : P → PrefixName) (move : Fin 4 → P → P) (k : ℕ) (x : P) : Bool :=
  if h : k.unpair.1 = 0 then false else
    let n := k.unpair.1-1
    columnWord (seed x n)
      (recursiveJumpTape seed move (n/4) (move (neighborSlot n) x)) k.unpair.2
termination_by k
decreasing_by have hle := Nat.unpair_left_le k; omega

def orbitalNodeTape (seed : P → PrefixName) (move : Fin 4 → P → P) (x : P) : Tape :=
  fun k => recursiveJumpTape seed move k x

def orbitalNodePayload (seed : P → PrefixName) (move : Fin 4 → P → P) (x : P) : Tape :=
  fun n => recursiveJumpTape seed move (n/4) (move (neighborSlot n) x)

theorem orbitalNode_reads (seed : P → PrefixName) (move : Fin 4 → P → P) (x : P) (n t : ℕ) :
    orbitalNodeTape seed move x (Nat.pair (n+1) t) =
      columnWord (seed x n) (orbitalNodePayload seed move x n) t := by
  unfold orbitalNodeTape
  rw [recursiveJumpTape]
  simp [Nat.unpair_pair,orbitalNodePayload]

theorem orbitalNode_unpaddedJ_reduces (seed : P → PrefixName) (move : Fin 4 → P → P) (x : P) :
    physicalTapeReducesTo (jumpCode (seed x) (orbitalNodePayload seed move x))
      (orbitalNodeTape seed move x) := by
  have h : ActualTotalRecursiveIn {physicalTapeOracle (orbitalNodeTape seed move x)}
      (fun n => (orbitalNodeTape seed move x n).toNat) := Nat.RecursiveIn.oracle _ rfl
  open ActualTotalRecursiveIn in
    apply nativeRecursiveIn_pointwise_eq (comp h (pair (comp succ left) right))
  intro n
  simp [physicalTapeOracle,orbitalNode_reads,jumpCode]

theorem orbitalNode_single_move_below_jump (seed : P → PrefixName) (move : Fin 4 → P → P)
    (x : P) (i : Fin 4) :
    physicalTapeReducesTo (orbitalNodeTape seed move (move i x))
      (exactNativeJump (orbitalNodeTape seed move x)) := by
  have hJ := exactNativeJump_mono (orbitalNode_unpaddedJ_reduces seed move x)
  have hP := literal_jumpCode_payload_from_same_length (seed x) (orbitalNodePayload seed move x)
  have h := physicalTapeReducesTo_trans hP hJ
  have h' : ActualTotalRecursiveIn {physicalTapeOracle (exactNativeJump (orbitalNodeTape seed move x))}
      (fun n => (orbitalNodePayload seed move x n).toNat) := h
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp h'
    (ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.const i.val)
      (ActualTotalRecursiveIn.mulConst 4)))
  intro n
  have he : neighborSlot (i.val+4*n) = i := by
    apply Fin.ext
    simp [neighborSlot, Nat.mod_eq_of_lt i.isLt]
  simp [orbitalNodePayload,he,physicalTapeOracle,orbitalNodeTape,Nat.add_mul_div_left _ _ (show 0 < 4 by decide),Nat.div_eq_of_lt i.isLt]

end InvariantsUniversality.SmoothFiber9416.JumpCode
