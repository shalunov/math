import RR.Approximation
import IUYuMassQueries
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
namespace RR.Prediction
noncomputable section
open scoped Classical
local notation "R" => ActualTotalRecursiveIn
variable {x y z w : Tape} {B K : ℕ → ℕ → Prop}

theorem domain_semi (e : ℕ) (x : Tape) :
    Semi (tapeOracle x) (fun i => W e x i = true) := by
  simp only [W_spec,← records_exact,records]
  apply semi_ex
  apply semi_ex
  exact semi_check ((check_valid .right).and
    (check_row .right (.const _) (projL .left) (projR .left)))

theorem semi_iff (x w : Tape) :
    Semi (tapeOracle x) (fun i => w i = true) ↔ ∃ e, W e x = w := by
  constructor
  · intro h
    obtain ⟨g,hg,e⟩ := guard h (.const 0)
    apply (W_exact x w).mpr
    exact ⟨g,hg,fun i => by simp [Part.dom_iff_mem,e]⟩
  rintro ⟨e,rfl⟩
  exact domain_semi _ _

theorem dec.mono (h : dec (tapeOracle x) K) (le : ActualTuringLe x y) :
    dec (tapeOracle y) K := recursive_oracle_mono le h

theorem finite_patch {f : ℕ → ℕ} (hf : R (tapeOracle y) f)
    (l : ℕ) (good : ∀ i ≥ l, f i = tapeNat w i) : ActualTuringLe w y := by
  obtain ⟨m,_,hm⟩ := bit_cover w l
  have hr : R (tapeOracle y) (fun i => if i < l then tapeNat m.testBit i else f i) :=
    by
      convert (Check.lt .id (.const l)).branch (digit_r (.const m) .id) hf using 1
      funext i
      by_cases h : i < l <;> simp [h]
  have h : (fun i => if i < l then tapeNat m.testBit i else f i) = tapeNat w := by
    funext i
    split
    · rename_i g
      exact congrArg Bool.toNat (hm i g)
    · rename_i g
      exact good _ (le_of_not_gt g)
  rw [h] at hr
  exact hr

theorem dominates (b : dec (tapeOracle x) B) (hb : codes B y) (le : ActualTuringLe x y)
    (hz : ActualTuringLe z y) (ml : MartinLofRelative x z)
    (u : dec (tapeOracle x) K) (hw : codes K w) : ActualTuringLe w y := by
  obtain ⟨a,ha⟩ := (tape_evaluator_exact y (fun i => Part.some (tapeNat z i))).mp hz
  let c := exprAt a
  have e (i : ℕ) : Evaluates (tapeNat y) c i (tapeNat z i) :=
    (ha i _).mpr (Part.mem_some_iff.mpr rfl)
  have ex := ready_exists hb e
  have g := ready_check (b.mono le) c hz
  let f (k : ℕ) := Nat.find (ex k)
  have fr : R (tapeOracle y) f := least_checked (F:=ready B c y z) g ex
  obtain ⟨l,hl⟩ := prediction (P:=guess B K c) (guess_semi b u c) (guess_unique B K c) ml
  have d := Check.ex (F:=K) fr (u.mono le)
  refine finite_patch d l (fun i hi => ?_)
  have eq : (∃ j < f i, K i j) ↔ w i = true := by
    rw [hw]
    constructor
    · rintro ⟨j,_,h⟩
      exact ⟨j,h⟩
    intro live
    have fst : first K i (Nat.find live) :=
      ⟨Nat.find_spec live,fun j hj => Nat.find_min live hj⟩
    refine ⟨_,lt_of_not_ge (fun gt => hl i hi ?_),fst.1⟩
    exact late_hit hb (Nat.find_spec (ex i)) gt fst
  change flag (∃ j < f i, K i j) = tapeNat w i
  rw [eq]
  unfold tapeNat
  cases w i <;> simp [flag]

/-- A direct ML-test proof of relative c.e. completeness. The two indices
may depend on the oracle. No uniform selection across inputs is used. -/
theorem complete_ce (le : ActualTuringLe x y) (h : DegreeCE x y) (rnd : RandomBelow x y) :
    ∀ w, DegreeCE x w → ActualTuringLe w y := by
  obtain ⟨z,hz,ml⟩ := rnd
  obtain ⟨e,he⟩ := h
  obtain ⟨a,b⟩ := (actualDegree_eq_iff _ _).mp he
  obtain ⟨B,d,hb⟩ := domain_semi e x
  intro w hw
  obtain ⟨j,hj⟩ := hw
  obtain ⟨K,u,hk⟩ := domain_semi j x
  exact ((actualDegree_eq_iff _ _).mp hj).2.trans
    ((dominates (B:=B) (K:=K) d hb (le.trans b) (hz.trans b) ml u hk).trans a)

end
end RR.Prediction
