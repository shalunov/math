import RR.Decorrelation
import RR.Stack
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
namespace RR.Round
noncomputable section

def relation (e : ℕ → ℕ) (X : Record) (k : ℕ) :=
  Nat.pair 0 k.unpair.2 ∈ simulate (tag (exprAt (e k.unpair.1))) X

theorem relation_test {e : ℕ → ℕ} (h : Num e) : Test (relation e) := by
  have g : Num (fun i => tag (exprAt (e i))) := by
    have t := Compiler.prim (Compiler.translate_pr.comp Primrec.id (Primrec.const (tag .oracle)))
    simpa only [Compiler.translate_exact,Compiler.subst_id] using
      (show Num (fun i => Compiler.translate (e i) (tag .oracle)) from fun O => (t O).comp (h O))
  unfold relation
  simp only [simulate,Set.mem_ofPred_eq,Nat.unpair_pair]
  apply test_ex
  apply test_ex
  apply Test.and (test_check (fun _ => valid_mask .right (projR .left)))
  apply Test.and (test_check fun O => check_row (projR .left)
    ((g O).comp (projL (projL .left))) (.const 0) (projR (projL .left)))
  apply test_all (fun _ => projR .left)
  exact test_mem fun _ => .pair .right (digit_r (projR .left) .right)

theorem relation_exact (e : ℕ → ℕ) (x : Tape) (i j : ℕ) :
    relation e (graph x) (Nat.pair i j) ↔ Evaluates (tapeNat x) (exprAt (e i)) 0 j := by
  simp only [relation,Nat.unpair_pair,simulate_exact]

def indexed (k : ℕ → ℕ) : Record := {p | p.unpair.2 = k p.unpair.1}

theorem uniform_choice {P : Record → ℕ → Prop} (h : Test P) (z : Point)
    (t : ∀ i, ∃ j, P (cuts z) (Nat.pair i j)) :
    ∃ (k : Tape → ℕ → ℕ) (F : Record → Record), Measurable k ∧ Operator F ∧
      (∀ r i, P (cuts z) (Nat.pair i (k r i))) ∧
      ∀ᵐ r ∂fairHaar, F (columns (cuts z) (graph r)) = indexed (k r) := by
  let D := fun (X : Record) j => ∃ n, Nat.pair (Nat.pair (n+1) j) 1 ∈ X
  have d : Test D := by
    unfold D
    apply test_ex
    exact test_mem fun _ => .pair (.pair (.sum .right (.const 1)) .left) (.const 1)
  let G := fun X => {j | D X j}
  have eq (r : Tape) : G (graph (name z r)) = cuts z := by
    ext i
    rw [yes]
    simp only [G,D,Set.mem_ofPred_eq,graph_pair,tapeNat]
    apply exists_congr
    intro j
    cases name z r (Nat.pair (j+1) i) <;> decide
  obtain ⟨e,u,g⟩ := Fetch.program (P:=fun X i => P (G X) i) (h.comp d)
  have a (r : Tape) (i : ℕ) : ∃ j, Evaluates (tapeNat (name z r)) (exprAt (e i)) 0 j :=
    (g _ _).1 (by rw [eq];exact t i)
  choose k b using a
  let E := fun X => {i | relation e X i}
  have f : Operator E := relation_test u
  have w (r : Tape) (i j : ℕ) : Nat.pair i j ∈ E (graph (name z r)) ↔ j = k r i := by
    change relation e (graph (name z r)) (Nat.pair i j) ↔ j = k r i
    rw [relation_exact,evaluates_denote]
    have m := (evaluates_denote _ _ _ _).mp (b r i)
    exact ⟨fun v => Part.mem_unique v m,fun v => v.symm ▸ m⟩
  refine ⟨k,_,?_,f.comp forward_op,?_,?_⟩
  · apply Measurable.of_eval
    intro i
    apply measurable_to_countable'
    intro j
    have l := (Slice.graph_obs (name_measurable z)).run f (Nat.pair i j)
    simpa only [w,eq_comm,Set.preimage,Set.mem_singleton_iff] using l
  · intro r i
    have v := (g _ _).2 _ (b r i)
    rwa [eq] at v
  filter_upwards [forward_ae z] with r l
  change E (forward (columns (cuts z) (graph r))) = indexed (k r)
  rw [l]
  ext p
  simpa only [Nat.pair_unpair,indexed,Set.mem_ofPred_eq] using w r p.unpair.1 p.unpair.2

end
end RR.Round
