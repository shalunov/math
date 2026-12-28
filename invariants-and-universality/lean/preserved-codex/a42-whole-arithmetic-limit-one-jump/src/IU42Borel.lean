/-
Borel predicates for ordinary jump programs, Turing comparison and
correctness of an entire finite tower. All product spaces in the theorem
carry their product Borel structures.
-/
import IU42Transport
import IUGameBasic

open Set MeasureTheory
set_option autoImplicit false
noncomputable section
namespace IUA42

abbrev SeqNat := ℕ → ℕ

variable {α : Type} [MeasurableSpace α] {ι : Sort*} [Countable ι]

theorem mEx {P : α → ι → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∃ i, P x i} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h

theorem mAll {P : α → ι → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i, P x i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

theorem mConst (P : Prop) : MeasurableSet { _x : α | P } := by
  by_cases h : P <;> simp [h]

theorem mAnd {p q : α → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} := hp.inter hq

theorem mOr {p q : α → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∨ q x} := hp.union hq

theorem mCongr {p q : α → Prop} (h : ∀ x, p x ↔ q x) (hp : MeasurableSet {x | p x}) :
    MeasurableSet {x | q x} :=
  (show {x | p x} = {x | q x} from Set.ext h) ▸ hp

theorem mBool {f : α → Bool} (h : MeasurableSet {x | f x = true}) : Measurable f := by
  have he : (fun x => if f x = true then true else false) = f := by
    funext x; cases f x <;> rfl
  rw [← he]
  exact Measurable.ite h measurable_const measurable_const

theorem mPrefix {f : α → Tape} (hf : Measurable f) (k : ℕ) (P : List ℕ → Prop) :
    MeasurableSet {x | P (pref (f x) k)} := by
  induction k generalizing P with
  | zero => exact mConst (P [])
  | succ k ih =>
    have he (x : α) : (∃ b : Bool, f x k = b ∧ P (pref (f x) k ++ [b.toNat])) ↔
        P (pref (f x) (k+1)) := by simp [pref_succ]
    exact mCongr he (mEx fun b =>
      mAnd (measurableSet_eq_fun ((measurable_pi_apply k).comp hf) measurable_const)
        (ih (fun L => P (L ++ [b.toNat]))))

theorem measurable_J : Measurable J := by
  refine Measurable.of_eval fun e => mBool ?_
  have he (y : Tape) : (∃ w v, v ∈ trial y e e w) ↔ J y e = true := by
    rw [J_true,phi,Nat.rfindOpt_dom]
  refine mCongr he (mEx fun w => mEx fun v => ?_)
  exact mPrefix measurable_id w.unpair.1 fun L => v ∈ tryAt e e L w.unpair.2

theorem measurable_iter (n : ℕ) : Measurable (iter n) := measurable_J.iterate n
theorem measurable_A : Measurable A :=
  Measurable.of_eval fun i => (measurable_pi_apply i.unpair.2).comp (measurable_iter i.unpair.1)

theorem mComputation {x y : α → Tape} (hx : Measurable x) (hy : Measurable y)
    (e i k : ℕ) : MeasurableSet {z | (x z k).toNat ∈ phi (y z) e i} := by
  have he (z : α) : (∃ b : Bool, x z k = b ∧ ∃ l, sim e i (pref (y z) l) = some b.toNat)
      ↔ (x z k).toNat ∈ phi (y z) e i := by simp [sim_iff]
  exact mCongr he (mEx fun b => mAnd (measurableSet_eq_fun ((measurable_pi_apply k).comp hx)
    measurable_const) (mEx fun l => mPrefix hy l fun L => sim e i L = some b.toNat))

theorem measurable_red {x y : α → Tape} (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {z | Red (x z) (y z)} :=
  mCongr (fun z => (red_iff (x z) (y z)).symm)
    (mEx fun e => mAll fun i => mComputation hx hy e i i)

theorem measurable_correct {F : Tape → Tape} (hF : Measurable F) (n p : ℕ) :
    MeasurableSet {x | Correct x (F x) n p} := by
  unfold Correct Serves
  exact mAll fun j => (mConst (j ≤ n)).imp (mAll fun k =>
    mComputation (measurable_iter j) hF p (slot (j+1) k) k)

theorem measurable_eligible {F : Tape → Tape} (hF : Measurable F) (n b : ℕ) :
    MeasurableSet {x | Eligible x (F x) n b} :=
  mEx fun w => mAnd (mConst (fits w b)) (measurable_correct hF n (program w n))

end IUA42
