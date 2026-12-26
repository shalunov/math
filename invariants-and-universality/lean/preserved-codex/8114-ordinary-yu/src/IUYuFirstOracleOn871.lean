import IU864RawRelativeOn871 import IUYuBankBorel

/-! §8.11.4, InvariantChoice.tex 1867–1873. Least numerical program on the
domain where a relatively random representative of the oracle degree exists. -/

namespace InvariantsUniversality.InvariantChoice.YuFirstOracle

open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

variable {X : Type*}

noncomputable def b (h : X → Tape) (e : ℕ) (x : X) : Tape :=
  fun n => decide (expressionBank (fun _ => 0) e (tapeNat (h x)) n = 1)

def Succeeds (a h : X → Tape) (x : X) (e : ℕ) : Prop :=
  exprIndex (exprAt e) = e ∧
  MatchesTape (exprAt e) (h x) (b h e x) ∧
  actualTapeDegreeSame (h x) (b h e x) ∧
  MartinLofRelative (a x) (b h e x)

def D (a h : X → Tape) : Set X :=
  {x | ∃ e : ℕ, Succeeds a h x e}

/-- Compile the given representative itself and recover all of its bits. -/
theorem succeeds_of_witness (a h : X → Tape) (x : X) (y : Tape)
    (hd : actualTapeDegreeSame (h x) y) (hr : MartinLofRelative (a x) y) :
    ∃ e : ℕ, b h e x = y ∧ Succeeds a h x e := by
  obtain ⟨c, hc⟩ := (compilesTape_iff_actual_recursiveIn y (h x)).mpr hd.2
  have he := expressionBank_exact (fun _ => 0) (tapeNat (h x)) c (tapeNat y) hc
  have out : b h (exprIndex c) x = y := by
    funext n
    unfold b
    rw [he]
    change decide ((y n).toNat = 1) = y n
    cases y n <;> rfl
  refine ⟨exprIndex c, out, ?_⟩
  unfold Succeeds
  rw [exprAt_index, out]
  exact ⟨rfl, hc, hd, hr⟩

theorem mem_D_iff (a h : X → Tape) (x : X) :
    x ∈ D a h ↔ ∃ y : Tape, actualTapeDegreeSame (h x) y ∧ MartinLofRelative (a x) y := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨b h e x, he.2.2⟩
  · rintro ⟨y, hd, hr⟩
    obtain ⟨e, _, he⟩ := succeeds_of_witness a h x y hd hr
    exact ⟨e, he⟩

variable [MeasurableSpace X]

theorem measurable_b (h : X → Tape) (hh : Measurable h) (e : ℕ) :
    Measurable (b h e) := by
  have bank := (expressionBank_borel (fun _ => 0) e).comp
    (tapeNat_continuous.measurable.comp hh)
  apply measurable_pi_iff.mpr
  intro n
  exact (measurable_of_countable (fun t : ℕ => decide (t = 1))).comp
    ((measurable_pi_apply n).comp bank)

theorem measurableSet_succeeds (a h : X → Tape) (ha : Measurable a) (hh : Measurable h)
    (e : ℕ) : MeasurableSet {x : X | Succeeds a h x e} := by
  have hb := measurable_b h hh e
  have guard : MeasurableSet {_x : X | exprIndex (exprAt e) = e} := MeasurableSet.const _
  exact guard.inter ((matchesTape_measurable h (b h e) hh hb (exprAt e)).inter
    ((actualTapeDegreeSame_borel.preimage (hh.prodMk hb)).inter
      (martinLofRelative_borel.preimage (ha.prodMk hb))))

theorem first_oracle_program
    (a h : X → Tape) (ha : Measurable a) (hh : Measurable h) :
    (∀ e : ℕ, Measurable (b h e) ∧
      MeasurableSet {x : X | Succeeds a h x e}) ∧
    MeasurableSet (D a h) ∧
    (∀ x : X, x ∈ D a h ↔
      ∃ y : Tape, actualTapeDegreeSame (h x) y ∧
        MartinLofRelative (a x) y) ∧
    ((∀ x : X, ∃ y : Tape, actualTapeDegreeSame (h x) y ∧
        MartinLofRelative (a x) y) → D a h = Set.univ) ∧
    ∃ k : D a h → ℕ, Measurable k ∧
      (∀ z : D a h, Succeeds a h z.val (k z) ∧
        ∀ j : ℕ, j < k z → ¬ Succeeds a h z.val j) ∧
      Measurable (fun z : D a h => b h (k z) z.val) ∧
      ∀ R : X → X → Prop,
        (∀ x y : X, R x y → actualTapeDegreeSame (h x) (h y)) →
        ∀ z w : D a h, R z.val w.val →
          actualTapeDegreeSame
            (b h (k z) z.val) (b h (k w) w.val) := by
  classical
  have tests := measurableSet_succeeds a h ha hh
  refine ⟨fun e => ⟨measurable_b h hh e, tests e⟩, ?_, mem_D_iff a h, ?_, ?_⟩
  · rw [D, Set.ofPred_exists]
    exact MeasurableSet.iUnion tests
  · intro H
    exact Set.eq_univ_of_forall fun x => (mem_D_iff a h x).mpr (H x)
  · have exists_code (z : D a h) : ∃ e : ℕ, Succeeds a h z.val e := z.property
    have test (e : ℕ) : MeasurableSet {z : D a h | Succeeds a h z.val e} :=
      (tests e).preimage measurable_subtype_coe
    let k (z : D a h) := Nat.find (exists_code z)
    have success (z : D a h) : Succeeds a h z.val (k z) := Nat.find_spec (exists_code z)
    refine ⟨k, measurable_find exists_code test,
      fun z => ⟨success z, fun _ hj => Nat.find_min (exists_code z) hj⟩, ?_, ?_⟩
    · exact Measurable.find (f := fun e (z : D a h) => b h e z.val)
        (p := fun e (z : D a h) => Succeeds a h z.val e)
        (fun e => (measurable_b h hh e).comp measurable_subtype_coe) test exists_code
    · intro R hR z w hzw
      have eqv := actualTapeDegreeSame_equivalence
      exact eqv.trans (eqv.symm (success z).2.2.1)
        (eqv.trans (hR z.val w.val hzw) (success w).2.2.1)

#print axioms succeeds_of_witness
#print axioms mem_D_iff
#print axioms measurable_b
#print axioms measurableSet_succeeds
#print axioms first_oracle_program

end InvariantsUniversality.InvariantChoice.YuFirstOracle
