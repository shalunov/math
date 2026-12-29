import RR.Enumeration
import RR.Interfaces

open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Transport
namespace RR.Enum
noncomputable section
open scoped Classical
local notation "R" => ActualTotalRecursiveIn
variable {O : Set (ℕ →. ℕ)} {x y : Tape} {t e i v m : ℕ → ℕ}

def graph (x : Tape) : Record := {p | p.unpair.2 = tapeNat x p.unpair.1}

theorem graph_pair (x : Tape) (i v : ℕ) : Nat.pair i v ∈ graph x ↔ v = tapeNat x i := by
  simp [graph]

theorem Semi.choose {P : ℕ → ℕ → Prop}
    (h : Semi O (fun p => P p.unpair.1 p.unpair.2)) (g : ∀ i, ∃ j, P i j) :
    ∃ f, R O f ∧ ∀ i, P i (f i) := by
  obtain ⟨T,d,e⟩ := h
  let D (i j : ℕ) := flag (¬ T (Nat.pair i j.unpair.1) j.unpair.2)
  have dr : R O (fun p => D p.unpair.1 p.unpair.2) := by
    simpa only [D, Nat.unpair_pair,Check] using
      d.not.reindex (.pair (.pair .left (projL .right)) (projR .right))
  have c (i j : ℕ) : D i j = 0 ↔ T (Nat.pair i j.unpair.1) j.unpair.2 := by
    simp [D,flag]
  have u (i j : ℕ) : P i j ↔ ∃ t, T (Nat.pair i j) t := by simpa using e (Nat.pair i j)
  have live (i : ℕ) : ∃ j, D i j = 0 := by
    obtain ⟨j,hj⟩ := g i
    obtain ⟨t,ht⟩ := (u i j).mp hj
    exact ⟨Nat.pair j t,(c _ _).mpr (by simpa using ht)⟩
  refine ⟨_,projL (least_witness_recursive D dr live),fun i => ?_⟩
  exact (u _ _).mpr ⟨_,(c _ _).mp (Nat.find_spec (live i))⟩

theorem graph_ce (x : Tape) : CE (tapeOracle x) (fun _ => graph x) :=
  semi_check (Check.eq (projR .right) (lookup (projL .right)))

theorem ce_graph {x y : Tape} (h : CE (tapeOracle y) (fun _ => graph x)) :
    ActualTuringLe x y := by
  unfold CE at h
  have d : Semi (tapeOracle y) (fun p => p.unpair.2 = tapeNat x p.unpair.1) := by
    simpa only [Nat.unpair_pair,graph,Set.mem_ofPred_eq] using h.sub (.pair (.const 0) .id)
  obtain ⟨f,hf,e⟩ := Semi.choose (P:=fun i j => j = tapeNat x i) d (fun _ => ⟨_,rfl⟩)
  change R (tapeOracle y) (tapeNat x)
  exact (funext e : f = tapeNat x) ▸ (show R (tapeOracle y) f from hf)

theorem digit_r (hm : R O m) (hi : R O i) :
    R O (fun k => tapeNat (m k).testBit (i k)) := by
  have c := bit hm hi
  unfold Check at c
  convert c using 1
  funext k
  simp only [tapeNat,flag]
  by_cases h : (m k).testBit (i k) = true
  · simp [h]
  simp [Bool.eq_false_iff.mpr h]

set_option maxHeartbeats 3000000 in
theorem rule_mask (hm : R O m) (ht : R O t) (he : R O e) (hi : R O i) (hv : R O v) :
    Check O (fun k => rule (m k).testBit (t k) (e k) (i k) (v k)) := by
  unfold rule
  dsimp only
  numeric_steps
  all_goals first
    | exact digit_r hm hi
    | exact ht.comp .left
    | exact he.comp .left
    | exact hi.comp .left
    | exact hv.comp .left
    | exact ht.comp (.comp .left .left)
    | exact he.comp (.comp .left .left)
    | exact hi.comp (.comp .left .left)

theorem valid_mask (hm : R O m) (ht : R O t) :
    Check O (fun k => Valid (m k).testBit (t k)) := by
  let F (k z : ℕ) := row (t k) z.unpair.1 z.unpair.2.unpair.1 z.unpair.2.unpair.2 →
    rule (m k).testBit (t k) z.unpair.1 z.unpair.2.unpair.1 z.unpair.2.unpair.2
  have h : Check O (fun p => F p.unpair.1 p.unpair.2) :=
    .imp (check_row (ht.comp .left) (projL .right) (projL (projR .right)) (projR (projR .right)))
      (rule_mask (hm.comp .left) (ht.comp .left) (projL .right)
        (projL (projR .right)) (projR (projR .right)))
  apply (Check.all (F:=F) ht h).congr
  intro k
  constructor
  · intro g a b c r
    have u := g (Nat.pair a (Nat.pair b c)) (bit_bound r)
    simp only [F,Nat.unpair_pair] at u
    exact u r
  · exact fun g z _ => g _ _ _

theorem valid_transfer {t : ℕ} (h : Valid x t) (g : ∀ i < t, tapeNat x i = tapeNat y i) :
    Valid y t := by
  intro e i v r
  have lt : i < t :=
    lt_of_le_of_lt ((Nat.left_le_pair i v).trans (Nat.right_le_pair e _)) (bit_bound r)
  have u := h e i v r
  unfold rule at *
  rw [g i lt] at u
  exact u

/-- All finite transcripts, requiring every bit of the guessed prefix positively. -/
def simulate (e : ℕ) (X : Record) : Record :=
  {k | ∃ t m : ℕ, Valid m.testBit t ∧ row t e k.unpair.1 k.unpair.2 ∧
    ∀ i < t, Nat.pair i (tapeNat m.testBit i) ∈ X}

theorem simulate_op (c : ℕ) : Operator (simulate c) := by
  constructor
  · rintro k X ⟨t,m,h,r,u⟩
    let f (i : ℕ) := Nat.pair i (tapeNat m.testBit i)
    refine ⟨(Finset.range t).image f,?_,fun Y g =>
      ⟨t,m,h,r,fun i hi => g (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)⟩⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact u _ (Finset.mem_range.mp hj)
  intro O A h
  unfold CE at *
  simp only [simulate,Set.mem_ofPred_eq]
  apply semi_ex
  apply semi_ex
  apply Semi.and (semi_check (valid_mask .right (projR .left)))
  apply Semi.and (semi_check (check_row (projR .left) (.const c)
    (projL (projR (projL .left))) (projR (projR (projL .left)))))
  apply semi_all (projR .left)
  simpa only [Nat.unpair_pair] using h.sub (.pair (projL (projL (projL .left)))
    (.pair .right (digit_r (projR .left) .right)))

theorem simulate_exact (x : Tape) (c : Expr) (k : ℕ) :
    k ∈ simulate (tag c) (graph x) ↔ Evaluates (tapeNat x) c k.unpair.1 k.unpair.2 := by
  rw [← records_exact]
  constructor
  · rintro ⟨t,m,h,r,u⟩
    exact ⟨t,valid_transfer h (fun i hi => (graph_pair _ _ _).mp (u i hi)),r⟩
  rintro ⟨t,h,r⟩
  obtain ⟨m,_,hm⟩ := bit_cover x t
  have u (i : ℕ) (hi : i < t) : tapeNat m.testBit i = tapeNat x i :=
    congrArg Bool.toNat (hm i hi)
  exact ⟨t,m,valid_transfer h (fun i hi => (u i hi).symm),r,
    fun i hi => (graph_pair _ _ _).mpr (u i hi)⟩

theorem graph_iff (x y : Tape) : Reduces (graph x) (graph y) ↔ ActualTuringLe x y := by
  constructor
  · rintro ⟨F,f,h⟩
    apply ce_graph
    rw [← h]
    exact f.2 _ _ (graph_ce y)
  intro h
  obtain ⟨c,hc⟩ := (tape_evaluator_exact y (fun i => Part.some (tapeNat x i))).mp h
  refine ⟨_,simulate_op (tag (exprAt c)),?_⟩
  ext k
  rw [simulate_exact,hc,Part.mem_some_iff]
  rfl

end
end RR.Enum
