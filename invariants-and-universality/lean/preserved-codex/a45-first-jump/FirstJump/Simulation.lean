import RR.Pullback

/-! Two nested partial computations as one positive observation. Each queried
answer of the first computation must be a converged binary answer. The input
records may be partial and the tested tape supplies positive evidence for all
bits of an emitted word. -/

open Set Encodable
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum RR.Transport RR.Universal

namespace FirstJump.Simulation
noncomputable section
open scoped Classical

/-- Interleave two partial binary graphs, ignoring all nonbinary results. -/
def merge (A B : Record) : Record := {p | p.unpair.2 ≤ 1 ∧
  ((p.unpair.1 % 2 = 0 ∧ Nat.pair (p.unpair.1 / 2) p.unpair.2 ∈ A) ∨
   (¬ p.unpair.1 % 2 = 0 ∧ Nat.pair (p.unpair.1 / 2) p.unpair.2 ∈ B))}

theorem merge_op {F G : Record → Record} (h : Operator F) (k : Operator G) :
    Operator (fun X => merge (F X) (G X)) := by
  have hf : Test (fun X p => p ∈ F X) := h
  have hg : Test (fun X p => p ∈ G X) := k
  have index : Num (fun p => Nat.pair (p.unpair.1 / 2) p.unpair.2) := fun _ =>
    .pair (.comp (.divideConst (by decide : 0 < 2)) .left) .right
  have parity : Dec (fun p => p.unpair.1 % 2 = 0) := fun _ =>
    Check.eq (.comp (.modConst (by decide : 0 < 2)) .left) .zero
  exact (test_check (fun _ => Check.le .right (.const 1))).and
    (((test_check parity).and (hf.sub index)).or
      ((test_check (fun O => (parity O).not)).and (hg.sub index)))

theorem merge_exact (x y : Tape) : merge (graph x) (graph y) = graph (join (x,y)) := by
  ext p
  simp only [merge,mem_ofPred_eq,graph_pair]
  change _ ↔ p.unpair.2 = tapeNat (join (x,y)) p.unpair.1
  by_cases h : p.unpair.1 % 2 = 0
  · simp only [h,tapeNat,join,ite_true,true_and,not_true_eq_false,false_and,or_false]
    exact and_iff_right_of_imp fun e => by rw [e]; cases x (p.unpair.1 / 2) <;> decide
  simp only [h,tapeNat,join,ite_false,false_and,not_false_eq_true,true_and,false_or]
  exact and_iff_right_of_imp fun e => by rw [e]; cases y (p.unpair.1 / 2) <;> decide

private theorem simulation_exact {x y : Tape} {c : Expr} (h : MatchesTape c x y) :
    simulate (tag c) (graph x) = graph y := by
  ext p
  rw [simulate_exact]
  change _ ↔ p.unpair.2 = tapeNat y p.unpair.1
  exact ⟨fun u => evaluates_unique u (h _),fun e => by rw [e]; exact h _⟩

/-- The records for all computations on the second oracle. -/
def answers (i a : ℕ) (X : Record) : Record :=
  simulate (tag (exprAt a))
    (merge (simulate (tag (exprAt i)) (merge (proj 0 X) (proj 0 (proj 1 X))))
      (proj 0 (proj 1 (proj 1 X))))

theorem answers_op (i a : ℕ) : Operator (answers i a) :=
  (simulate_op _).comp
    (merge_op ((simulate_op _).comp (merge_op (proj_op 0) ((proj_op 0).comp (proj_op 1))))
      ((proj_op 0).comp ((proj_op 1).comp (proj_op 1))))

/-- An output at (n,j) must be a genuine finite word code. Its witness is
the word's length m and a numerical mask b, with arbitrary bits beyond m. -/
def nested (i a : ℕ) (X : Record) (n : ℕ) : Prop :=
  ∃ j b m : ℕ, Nat.pair (Nat.pair n j) (encode (tapePrefix b.testBit m)) ∈ answers i a X ∧
    ∀ t < m, Nat.pair t (tapeNat b.testBit t) ∈ proj 1 (proj 1 (proj 1 X))

theorem nested_test (i a : ℕ) : Test (nested i a) := by
  have ans : Test (fun X p => p ∈ answers i a X) := answers_op i a
  have bits : Test (fun X p => p ∈ proj 1 (proj 1 (proj 1 X))) :=
    (proj_op 1).comp ((proj_op 1).comp (proj_op 1))
  unfold nested
  apply test_ex
  apply test_ex
  apply test_ex
  apply Test.and
  · exact ans.sub fun _ =>
      .pair (.pair (projL (projL .left)) (projR (projL .left)))
        (prefix_r (projR .left) .right)
  apply test_all (fun _ => .right)
  exact bits.sub fun _ => .pair .right (digit_r (projR (projL .left)) .right)

theorem nested_exact (i a : ℕ) (f R s u y : Tape)
    (h : MatchesTape (exprAt i) (join (f,R)) y) (n : ℕ) :
    nested i a (columns (graph f) (columns (graph R) (columns (graph s) (graph u)))) n ↔
      (join (y,s),u) ∈ actualTestLevel a n := by
  simp only [nested,answers,RR.Universal.left,RR.Universal.right,merge_exact,
    simulation_exact h,simulate_exact,Nat.unpair_pair,graph_pair,actualTestLevel,mem_ofPred_eq]
  constructor
  · rintro ⟨j,b,m,ev,hu⟩
    refine ⟨j,tapePrefix b.testBit m,ev,?_⟩
    rw [rawCylinder_at]
    exact PiNat.mem_cylinder_iff.mpr fun t ht => (RR.Prediction.same_bit (hu t ht)).symm
  rintro ⟨j,w,ev,hu⟩
  change tapePrefix u w.length = w at hu
  obtain ⟨b,_,hb⟩ := bit_cover u w.length
  refine ⟨j,b,w.length,?_,fun t ht => congrArg Bool.toNat (hb t ht)⟩
  rw [prefix_eq hb,hu]
  exact ev

theorem nested_open (i a : ℕ) (f : Tape) (n : ℕ) :
    IsOpen {w : (Tape × Tape) × Tape |
      nested i a (columns (graph f) (columns (graph w.1.1)
        (columns (graph w.1.2) (graph w.2)))) n} := by
  let input (w : (Tape × Tape) × Tape) :=
    columns (graph f) (columns (graph w.1.1) (columns (graph w.1.2) (graph w.2)))
  have bit_open (k : ℕ) : IsOpen {w | k ∈ input w} := by
    unfold input
    apply cols_open (F := fun _ => graph f)
      (G := fun w : (Tape × Tape) × Tape =>
        columns (graph w.1.1) (columns (graph w.1.2) (graph w.2)))
    · exact graph_open (f := fun _ => f) continuous_const
    apply cols_open (F := fun w : (Tape × Tape) × Tape => graph w.1.1)
      (G := fun w : (Tape × Tape) × Tape => columns (graph w.1.2) (graph w.2))
    · exact graph_open (f := fun w : (Tape × Tape) × Tape => w.1.1) continuous_fst.fst
    exact cols_open (F := fun w : (Tape × Tape) × Tape => graph w.1.2) (G := fun w : (Tape × Tape) × Tape => graph w.2)
      (graph_open (f := fun w : (Tape × Tape) × Tape => w.1.2) continuous_fst.snd)
      (graph_open (f := fun w : (Tape × Tape) × Tape => w.2) continuous_snd)
  rw [isOpen_iff_forall_mem_open]
  intro w hw
  obtain ⟨d,hd,v⟩ := (nested_test i a).1 n (input w) hw
  refine ⟨⋂ k ∈ d, {z | k ∈ input z},?_,isOpen_biInter_finset (fun k _ => bit_open k),?_⟩
  · intro z h
    exact v _ fun k hk => mem_iInter₂.mp h k hk
  exact mem_iInter₂.mpr fun _ hk => hd hk

end
end FirstJump.Simulation
