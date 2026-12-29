import RR.Machine
import RR.Amplification
open RR.Transport RR.Enum RR.Generators RR.Lottery RR.Slice
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (split_join)
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (fairHaar)
open MeasureTheory Set Filter
open scoped Classical
namespace RR.Process
noncomputable section

def oddSlot (k : ℕ) := k+k+1
def setup (W : Record → Record) (X : Record) :=
  columns (row 1 X) (columns (W (row 0 X)) (columns {0} (perm oddSlot (row 0 X))))

theorem setup_op {W : Record → Record} (w : Operator W) : Operator (setup W) := by
  have o : Operator (fun _ => ({0}:Record)) := test_check (p:=fun k => k = 0)
    (fun _ => Check.eq .id (.const 0))
  have u : Num oddSlot := fun _ => .sum (.sum .id .id) (.const 1)
  exact (row_op 1).cols ((w.comp (row_op 0)).cols (o.cols ((perm_op u).comp (row_op 0))))

variable {r m : ℕ} (P : Process (Letter r) m) (c : Code (Letter r)) (b : Code (Fin m))
def experiment (W : Record → Record) (X : Record) (d : ℕ) :=
  Nat.pair d.unpair.2 (Nat.pair d.unpair.1.unpair.1 d.unpair.2) ∈
    (P.walks c b).allRuns (setup W X)

theorem experiment_test {W : Record → Record} (w : Operator W) : Test (P.experiment c b W) :=
  ((P.walks c b).all_op.comp (setup_op w)).test.sub
    fun _ => .pair .right (.pair (projL .left) .right)

theorem experiment_mass [NeZero m] {a : Cube.Point} {f : Tape → Tape} (h : P.H = record a f)
    (u : P.T = action false) (W : Record → Record) (v : Tape) (p n : ℕ) :
    fairHaar.real (Mass.event (P.experiment c b W) (P.H v) (Nat.pair p n)) =
      P.estimate v (W (P.H v)) p.unpair.1 n := by
  have odd : recode oddSlot (lifted a f v) = v := by
    funext i
    change lifted a f v (i+i+1) = v i
    rw [← two_mul]
    exact congrFun (congrArg Prod.snd (split_join (f (Cube.name a v),v))) i
  have s (t : Tape) : setup W (columns (P.H v) (graph t)) =
      state t (W (P.H v)) ([] : List (Letter r)) v := by
    simp only [setup,state,right_row,left_row,h,Slice.record,perm_graph,odd,Words.code]
  have e : Mass.event (P.experiment c b W) (P.H v) (Nat.pair p n) =
      P.playEvent c b (W (P.H v)) v p.unpair.1 n n [] := by
    ext t
    simp only [Mass.event,mem_ofPred_eq,experiment,Enum.Tree.allRuns,Nat.unpair_pair,s]
    exact P.walk_state u c b _ v _ _ _ [] _
  rw [e]
  exact (P.play_mass c b _ v _ _ _ []).2

def answer (W : Record → Record) (N : ℕ) (X : Record) (p : ℕ) :=
  ∃ n ≥ N, p.unpair.1 < n ∧ cut p n
    (fairHaar.real (Mass.event (P.experiment c b W) X (Nat.pair p n)))

theorem answer_test {W : Record → Record} (w : Operator W) (N : ℕ) :
    Test (P.answer c b W N) := by
  unfold answer
  apply test_ex
  apply Test.and
  · apply Test.congr (test_check (p:=fun t => ¬t.unpair.2 < N) fun _ =>
      (Check.lt .right (.const _)).not)
    simp
  apply Test.and (test_check fun _ => Check.lt (projL .left) .right)
  simp only [Nat.pair_unpair,cut]
  exact Mass.threshold_test (P.experiment_test c b w)
    (a:=fun t => lower t.unpair.1 * 2^t.unpair.2 + scale t.unpair.1)
    (b:=fun t => scale t.unpair.1 * 2^t.unpair.2)
    (fun _ => .sum (product (projL (projR .left)) (twoPow .right)) (projR (projR .left)))
    (fun _ => product (projR (projR .left)) (twoPow .right))

theorem forward (P : Process (Letter r) (2^15))
    {a : Cube.Point} {f : Tape → Tape} (h : P.H = record a f)
    (u : P.T = action false) {W : Record → Record} (w : P.Reads W) :
    ∀ᵐ v ∂fairHaar, v ∉ P.B → Reduces P.parameter (P.H v) := by
  let d := Lottery.code (J:=Letter r) (b:=18) (by rw [P.degree]; norm_num)
  let e := Lottery.code (J:=Fin (2^15)) (b:=15) (by rw [Fintype.card_fin])
  filter_upwards [P.uniform_rate (actual_expansion P u) w] with v t
  intro g
  obtain ⟨N,q⟩ := t g
  refine ⟨_,P.answer_test d e w.1 N,?_⟩
  ext p
  change P.answer d e W N (P.H v) p ↔ _
  simp only [answer,P.experiment_mass d e h u]
  exact (P.read_cut (u:=P.estimate v (W (P.H v)) p.unpair.1) (fun n s => q n s _)).symm
end
end RR.Process

namespace RR.Slice
noncomputable section

theorem positive_recovery (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f)
    (hi : Invariant f) : ∃ E : Record, 0 < fairHaar (recovers a f E) := by
  obtain ⟨P,h,t,W,w⟩ := actual_process a hf hi
  refine ⟨P.parameter,?_⟩
  have s : 0 < fairHaar P.Bᶜ := by
    have b := measureReal_compl (μ:=fairHaar) P.bad
    have p : 0 < fairHaar.real P.Bᶜ := by rw [b,probReal_univ]; linarith [P.small]
    apply lt_of_le_of_ne bot_le
    intro z
    change 0 = fairHaar P.Bᶜ at z
    rw [Measure.real,← z,ENNReal.toReal_zero] at p
    exact (lt_irrefl _) p
  apply s.trans_le
  apply measure_mono_ae
  filter_upwards [P.reverse,P.forward h t w] with v r y
  intro g
  change Reduces (record a f v) (columns P.parameter (graph v)) ∧
    Reduces P.parameter (record a f v)
  rw [← h]
  exact ⟨r g,y g⟩
end

/-- The same E works in both directions, witnesses strictness, and has a
pair of operators with joint probability exceeding 9/10. -/
theorem fixed_parameter (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f)
    (hi : Invariant f)
    (h : ∀ᵐ v ∂fairHaar, Strict (Cube.name a v) (f (Cube.name a v))) :
    ∃ E : Record, (Reduces (Cube.cuts a) E ∧ ¬ Reduces E (Cube.cuts a)) ∧
      (∀ᵐ v ∂fairHaar,
        Reduces (graph (f (Cube.name a v))) (columns E (graph v)) ∧
        Reduces (columns E (graph v)) (graph (f (Cube.name a v)))) ∧
      (∃ Θ Ψ, Operator Θ ∧ Operator Ψ ∧ Separation.Good Θ Ψ E) := by
  obtain ⟨E,p⟩ := positive_recovery a hf hi
  obtain ⟨s,t⟩ := positive_to_slice hf hi h p
  exact ⟨E,s,t,Separation.slice_good hf p⟩
end RR.Slice
