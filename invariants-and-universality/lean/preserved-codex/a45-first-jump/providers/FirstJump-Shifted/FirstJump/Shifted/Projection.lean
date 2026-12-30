import FirstJump.Minima.Basic
import FirstJump.Shifted.Names
import Mathlib.Order.PiLex

/-! Effective compact projection for the common class K. -/

open Set MeasureTheory
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 1400
open RR.Cube (Point cuts)
open RR.Universal (proj proj_op columns_op level level_mass raw raw_test raw_exact graph_open cols_open)
open InvariantsUniversality.Chapter8.MissingMass (split)
open InvariantsUniversality.Chapter8.RawBudgetGame (Word tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Encodable

/-- Test on a finite prefix of a fresh tape, uniformly in the prefix and index. -/
def cell (P : Record → ℕ → Prop) (X : Record) (p : ℕ) :=
  p.unpair.2.testBit ∈ RR.Mass.cells P X p.unpair.1.unpair.1 p.unpair.1.unpair.2

theorem cell_test {P : Record → ℕ → Prop} (h : Test P) : Test (cell P) := by
  apply Operator.query (F:=fun Y => {k | P Y k})
    (P:=fun X p j => j ∈ columns X (RR.Mass.partialGraph p.unpair.2.testBit p.unpair.1.unpair.2)) h
    (fun _ => projL .left)
  apply Test.or ((test_check fun _ => Check.eq (projL .right) (.const 0)).and
    (test_mem fun _ => projR .right))
  exact test_check fun _ =>
    (Check.eq (projL .right) (.const 1)).and
    ((Check.lt (projL (projR .right)) (projR (projL .left))).and
    (Check.eq (projR (projR .right)) (digit_r (projR .left) (projL (projR .right)))))

/-- Translate enumeration operators to the book's actual oracle programs. -/
theorem enumerate_event {P : Record → ℕ → Prop} (h : Test P) {X : Record} {y : Tape}
    (hx : Reduces X (graph y)) :
    ∃ g : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle y) g ∧
      ∀ l, oracleEnumeratedLevel g l = RR.Mass.event P X l := by
  obtain ⟨F,u,rfl⟩ := hx
  obtain ⟨g,hg,e⟩ := Minima.enumerate_event h (u.2 _ _ (graph_ce y))
  exact ⟨g,hg,fun n => (e n).symm⟩

/-- A finite common bound exists precisely when the whole fiber is covered. -/
theorem project_test {P : Record → ℕ → Prop} (h : Test P) :
    Test (fun X k => ∀ c : Tape, P (columns X (graph c)) k) := by
  have e : Test (fun X k => ∃ n : ℕ, ∀ m < 2^n, cell P X (Nat.pair (Nat.pair k n) m)) := by
    apply test_ex
    apply test_all (fun _ => twoPow .right)
    simpa only [Nat.pair_unpair] using cell_test h
  apply e.congr
  intro X k
  constructor
  · rintro ⟨n,a⟩ c
    obtain ⟨m,hm,d⟩ := bit_cover c n
    have b := a m hm
    simp only [cell,Nat.unpair_pair] at b
    have t : c ∈ RR.Mass.cells P X k n := RR.Mass.cells_read _ _ _ _ _ d b
    have u : c ∈ ⋃ i, RR.Mass.cells P X k i := Set.mem_iUnion.mpr ⟨n,t⟩
    rw [RR.Mass.cells_union h] at u
    exact u
  intro a
  have op (n) : IsOpen (RR.Mass.cells P X k n) := by
    apply isOpen_iff_forall_mem_open.mpr
    intro t ht
    exact ⟨PiNat.cylinder t n, fun r hr => RR.Mass.cells_read _ _ _ _ _
      (fun j hj => (PiNat.mem_cylinder_iff.mp hr j hj).symm) ht,
      PiNat.isOpen_cylinder (fun _ => Bool) _ _, PiNat.mem_cylinder_iff.mpr (fun _ _ => rfl)⟩
  obtain ⟨n,u⟩ := isCompact_univ.elim_directed_cover (RR.Mass.cells P X k) op
    (by rw [RR.Mass.cells_union h]; exact fun c _ => a c)
    (RR.Mass.cells_mono h X k).directed_le
  exact ⟨n,fun m _ => by simpa only [cell,Nat.unpair_pair] using u (mem_univ m.testBit)⟩

def interleave (X : Record) : Record := {k |
  (k.unpair.1 % 2 = 0 ∧ Nat.pair 0 (Nat.pair (k.unpair.1/2) k.unpair.2) ∈ X) ∨
  (k.unpair.1 % 2 ≠ 0 ∧ Nat.pair 1 (Nat.pair (k.unpair.1/2) k.unpair.2) ∈ X)}

theorem interleave_op : Operator interleave := by
  have a : Dec (fun k => k.unpair.1 % 2 = 0) := fun _ =>
    Check.eq (.comp (.modConst (by decide)) .left) (.const 0)
  have b (j : ℕ) : Num (fun k => Nat.pair j (Nat.pair (k.unpair.1/2) k.unpair.2)) :=
    fun _ => .pair (.const _) (.pair (.comp (.divideConst (by decide)) .left) .right)
  exact ((test_check a).and (test_mem (b 0))).or
    ((test_check fun O => (a O).not).and (test_mem (b 1)))

@[simp] theorem interleave_eq (b c : Tape) :
    interleave (columns (graph b) (graph c)) = graph (join (b,c)) := by
  ext k
  by_cases h : k.unpair.1 % 2 = 0 <;>
    simp only [interleave,Set.mem_ofPred_eq,col_zero,col_one,Nat.unpair_pair,graph,tapeNat,join,
      h,ite_true,ite_false,ne_eq,not_true_eq_false,not_false_eq_true,true_and,false_and,
      or_false,false_or]

def half (j : ℕ) (X : Record) := {k : ℕ | Nat.pair (2*k.unpair.1+j) k.unpair.2 ∈ X}

theorem half_op (j : ℕ) : Operator (half j) :=
  test_mem (fun _ => .pair (.sum (.comp (.mulConst 2) .left) (.const j)) .right)

@[simp] theorem half_zero (c : Tape) : half 0 (graph c) = graph (split c).1 := by
  ext k
  simp only [half,Set.mem_ofPred_eq,Nat.unpair_pair,add_zero,graph,tapeNat,split]

@[simp] theorem half_one (c : Tape) : half 1 (graph c) = graph (split c).2 := by
  ext k
  simp only [half,Set.mem_ofPred_eq,Nat.unpair_pair,graph,tapeNat,split]

def wrong (X : Record) (_l : ℕ) :=
  ∃ k, (evidence 0 (columns (proj 0 X) (half 0 (proj 1 X))) k ∧
      Nat.pair k 0 ∈ half 1 (proj 1 X)) ∨
    (evidence 1 (columns (proj 0 X) (half 0 (proj 1 X))) k ∧
      Nat.pair k 1 ∈ half 1 (proj 1 X))

theorem wrong_test : Test wrong := by
  have a (j : ℕ) : Test (fun X k =>
      evidence j (columns (proj 0 X) (half 0 (proj 1 X))) k) :=
    Operator.comp (F:=fun X => {k | evidence j X k}) (evidence_test j)
      (columns_op (proj_op 0) ((half_op 0).comp (proj_op 1)))
  have b : Test (fun X k => k ∈ half 1 (proj 1 X)) := (half_op 1).comp (proj_op 1)
  unfold wrong
  apply test_ex
  exact (((a 0).sub fun _ => .right).and (b.sub fun _ => .pair .right (.const 0))).or
    (((a 1).sub fun _ => .right).and (b.sub fun _ => .pair .right (.const 1)))

theorem wrong_iff (p : Point) (c : Tape) (k : ℕ) :
    wrong (columns (cuts p) (graph c)) k ↔ ¬ Names p c := by
  simp only [wrong,RR.Universal.left,RR.Universal.right,half_zero,half_one,evidence_yes,
    evidence_no,graph_pair,Names,Answer,tapeNat,not_forall]
  apply exists_congr
  intro i
  cases (split c).2 i <;> simp

def input (b : Tape) (p : Point) := columns (graph b) (cuts p)
def rejected (X : Record) (_l : ℕ) :=
  wrong (columns (proj 1 (proj 0 (proj 0 X))) (proj 1 X)) 0 ∨
    raw (columns (interleave (columns (proj 0 (proj 0 (proj 0 X))) (proj 1 X)))
      (proj 1 (proj 0 X))) 0

theorem rejected_test : Test rejected := by
  have b := proj_op 0
  have c := proj_op 1
  have a := columns_op (c.comp (b.comp b)) c
  have d := columns_op (interleave_op.comp (columns_op (b.comp (b.comp b)) c)) (c.comp b)
  have t : Test (fun X i => wrong (columns (proj 1 (proj 0 (proj 0 X))) (proj 1 X)) i) :=
    Operator.comp (F:=fun W => {i | wrong W i}) wrong_test a
  have v : Test (fun X i => raw (columns (interleave
      (columns (proj 0 (proj 0 (proj 0 X))) (proj 1 X))) (proj 1 (proj 0 X))) i) :=
    Operator.comp (F:=fun W => {i | raw W i}) raw_test d
  exact (t.sub (fun _ => .const 0)).or (v.sub (fun _ => .const 0))

def K (b : Tape) (p : Point) : Set Tape :=
  {m | ∃ c : Tape, Names p c ∧ m ∉ level (join (b,c)) 0}

def exclude (X : Record) (k : ℕ) := ∀ c : Tape, rejected (columns X (graph c)) k

theorem exclude_test : Test exclude := project_test rejected_test

theorem exclude_exact (b : Tape) (p : Point) (m : Tape) (k : ℕ) :
    exclude (columns (input b p) (graph m)) k ↔ m ∉ K b p := by
  simp only [exclude,rejected,input,RR.Universal.left,RR.Universal.right,wrong_iff,
    interleave_eq,raw_exact,K,Set.mem_ofPred_eq,not_exists,not_and,not_not]
  simp [imp_iff_not_or]

theorem effective_K {b : Tape} {p : Point} {c : Tape} (h : Names p c) :
    ∃ g : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle (join (b,c))) g ∧
      ∀ n, oracleEnumeratedLevel g n = (K b p)ᶜ := by
  have a : Reduces (input b p) (graph (join (b,c))) :=
    col_pair ((graph_iff _ _).mpr (join_projects _ _).1)
      ((names_cuts h).trans ((graph_iff _ _).mpr (join_projects _ _).2))
  obtain ⟨g,hg,w⟩ := enumerate_event exclude_test a
  exact ⟨g,hg,fun n => (w n).trans (Set.ext fun m => exclude_exact b p m n)⟩

theorem nonempty_K (b : Tape) (p : Point) : (K b p).Nonempty := by
  let c := nameTape p b
  have h : (level (join (b,c)) 0)ᶜ.Nonempty := by
    by_contra z
    have e := Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp z)
    have w := level_mass (join (b,c)) 0
    rw [e, measure_univ] at w
    simp [fairTestBudget] at w
  obtain ⟨m,hm⟩ := h
  exact ⟨m,c,nameTape_correct _ _,hm⟩

theorem closed_K {α : Type} [TopologicalSpace α] {b : α → Tape} {p : α → Point} {m : α → Tape}
    (hb : Continuous b) (hp : Continuous p) (hm : Continuous m) :
    IsClosed {z | m z ∈ K (b z) (p z)} := by
  have a (i) : IsOpen {z | i ∈ cuts (p z)} := by
    simpa only [RR.Cube.box,Set.mem_ofPred_eq,Finset.mem_singleton,forall_eq,Set.preimage_ofPred_eq] using
      (RR.Cube.box_open {i}).preimage hp
  let W (z) := columns (input (b z) (p z)) (graph (m z))
  have q (i) : IsOpen {z | i ∈ W z} :=
    cols_open (F:=fun z => input (b z) (p z)) (G:=fun z => graph (m z))
      (cols_open (F:=fun z => graph (b z)) (G:=fun z => cuts (p z)) (graph_open hb) a)
      (graph_open hm) i
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨s,hs,v⟩ := exclude_test.1 0 (W z) ((exclude_exact _ _ _ _).mpr hz)
  refine ⟨⋂ i ∈ s, {w | i ∈ W w},?_,isOpen_biInter_finset (fun i _ => q i),?_⟩
  · intro x t
    exact (exclude_exact _ _ _ 0).mp (v _ fun i hi => mem_iInter₂.mp t i hi)
  exact mem_iInter₂.mpr fun _ hi => hs hi

end
end FirstJump.Shifted
