import RR.Patch
open MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode rawCylinder_at)
open Set RR.Mass RR.Laws
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Enum RR.Cube
open scoped Classical
namespace RR.Fetch
noncomputable section

variable {P : Record → ℕ → Prop}

def task (P : Record → ℕ → Prop) (X : Record) (t : ℕ) :=
  req P X t.unpair.1.unpair.1.unpair.1 t.unpair.1.unpair.2 t.unpair.1.unpair.1.unpair.2 t.unpair.2

theorem task_test (h : Test P) : Test (task P) := by
  unfold task req
  apply Test.and
  · exact test_check fun O => (Check.eq (projR .left) (.const 0)).or
      (Check.lt (product (projR .left) (twoPow (projL .right)))
        (product (projR (projL .left))
          (size_num (fun _ => projR .right) (fun _ => twoPow (projL .right)) O)))
  apply Test.small _ (fun _ => projR .right)
  apply Operator.query (F:=fun Y => {k | P Y k})
    (P:=fun X p j => j ∈ columns X
      (partialGraph p.unpair.2.testBit p.unpair.1.unpair.2.unpair.1)) h
    (fun _ => projL (projL (projL .left)))
  apply Test.or ((test_check fun _ => Check.eq (projL .right) (.const 0)).and
    (test_mem fun _ => projR .right))
  exact test_check fun _ =>
    (Check.eq (projL .right) (.const 1)).and
    ((Check.lt (projL (projR .right)) (projL (projR (projL .left)))).and
    (Check.eq (projR (projR .right)) (digit_r (projR .left) (projL (projR .right)))))

def pos (k N j : ℕ) := Nat.pair (Nat.pair k N) j

theorem mesh_program (h : Test P) : ∃ e, Num e ∧ ∀ (a : Point) (k N j : ℕ),
    (j = 0 ∨ (j:ℝ) < N * fairHaar.real (event P (cuts a) k)) →
    total Binary.decode (exprAt (e (pos k N j))) (fun _ => True) a ∧
    ∀ r : Tape, Binary.decode r = a → ∀ d,
      r ∈ answer (exprAt (e (pos k N j))) (fun _ => True) d →
      patch d ⊆ event P (cuts a) k ∧ (j:ℝ) ≤ N * fairHaar.real (patch d) := by
  obtain ⟨G,u,w⟩ := Binary.uniform_read
  obtain ⟨e,g,t⟩ := program (P:=fun X i => task P (G X) i) ((task_test h).comp u)
  refine ⟨e,g,fun a k N j b => ?_⟩
  have s (r : Tape) (l : Binary.decode r = a) := t r (pos k N j)
  simp only [task,w,pos,Nat.unpair_pair] at s
  constructor
  · intro r l
    obtain ⟨d,v⟩ := (s r l).1 (by rw [l]; exact req_complete h b)
    exact ⟨d,trivial,v⟩
  intro r l d v
  exact req_sound h (by rw [← l]; exact (s r l).2 d v.2)

def upto (e : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, (e i + 1)

theorem upto_num {e : ℕ → ℕ} (h : Num e) : Num (upto e) := by
  intro O
  apply loop (fun _ n => upto e n) (fun _ j r => r + (e j + 1))
    (by simpa [upto] using (ActualTotalRecursiveIn.zero (O:=O))) _
    (fun _ _ => Finset.sum_range_succ _ _) (.const 0) .id
  exact .sum (projR .right) (.sum ((h O).comp (projL .right)) (.const 1))

def headroom (e : ℕ → ℕ) (K N : ℕ) := upto e (pos K N N + 1)

theorem headroom_num {e K N : ℕ → ℕ} (h : Num e) (x : Num K) (y : Num N) :
    Num (fun i => headroom e (K i) (N i)) := fun O =>
  (upto_num h O).comp (.sum (.pair (.pair (x O) (y O)) (y O)) (.const 1))

theorem covers (e : ℕ → ℕ) {k K N j : ℕ} (x : k ≤ K) (y : j ≤ N) :
    e (pos k N j) < headroom e K N := by
  have a : pos k N j ≤ pos K N N := by
    unfold pos
    have l := (strictMono_nat_of_lt_succ (f:=fun t => Nat.pair t N)
      (fun _ => Nat.pair_lt_pair_left _ (Nat.lt_succ_self _))).monotone x
    exact (show Monotone (fun t => Nat.pair (Nat.pair k N) t) from
      (show StrictMono (fun t => Nat.pair (Nat.pair k N) t) from
        fun _ _ u => Nat.pair_lt_pair_right _ u).monotone) y |>.trans
      ((show StrictMono (fun t => Nat.pair t N) from fun _ _ u =>
        Nat.pair_lt_pair_left _ u).monotone l)
  apply Nat.lt_of_succ_le
  exact Finset.single_le_sum (f:=fun t => e t+1) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le a))
end
end RR.Fetch
