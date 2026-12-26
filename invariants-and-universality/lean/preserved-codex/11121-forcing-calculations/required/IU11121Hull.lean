import IU11121Rows
import Mathlib.Tactic.DeriveCountable
import Mathlib.SetTheory.Cardinal.Regular

/-! Downward countability for the pinned model language. No collapse or
external induction on the model's membership relation is used. -/
open IU16410
namespace IU11121.Hull
universe u

deriving instance Countable for Formula

def width : Formula → ℕ
  | .eq i j | .mem i j => max i j + 1
  | .bot => 0
  | .imp p q => max (width p) (width q)
  | .all p => width p

def Agree {X : Type u} (n : ℕ) (s t : ℕ → X) : Prop := ∀ i, i < n → s i = t i

theorem extend {X : Type u} {n : ℕ} {s t : ℕ → X} (h : Agree n s t) (x : X) :
    Agree n (push x s) (push x t) := by
  rintro (_|i) hi
  · rfl
  · exact h i (Nat.lt_of_succ_lt hi)

theorem finite (M : Sets.{u}) (p : Formula) (s t : ℕ → M.obj) (h : Agree (width p) s t) :
    p.holds M.mem s ↔ p.holds M.mem t := by
  induction p generalizing s t with
  | eq i j => exact iff_of_eq (congrArg₂ Eq (h i (Nat.lt_succ_of_le (le_max_left i j)))
      (h j (Nat.lt_succ_of_le (le_max_right i j))))
  | mem i j => exact iff_of_eq (congrArg₂ M.mem (h i (Nat.lt_succ_of_le (le_max_left i j)))
      (h j (Nat.lt_succ_of_le (le_max_right i j))))
  | bot => exact Iff.rfl
  | imp p q ih jh =>
    exact imp_congr (ih s t (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))))
      (jh s t (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))))
  | all p ih => exact forall_congr' (fun x => ih _ _ (extend h x))

inductive Request
  | nil | nat | first | second | high | pair | union | power | app
  | ext | member | subset | induction | foundation | application
  | trans | hereditary | linear | linear' | graph | entry | image | inj | inj'
  | missing | preimage | equinum | ordinal | smaller | aleph | enumerate
  | counter | sep | repl | badfun | collision
  deriving Countable

inductive Code
  | nil
  | cons (a b : Code)
  | get (op : Request) (p : Formula) (args : Code)
  deriving Countable

variable (M : Sets.{u})

def req (op : Request) (p : Formula) (s : ℕ → M.obj) (z : M.obj) : Prop :=
  match op with
  | .nil => z = M.empty
  | .nat => z = M.omega
  | .first => z = M.omegaOne
  | .second => z = M.omegaTwo
  | .high => z = M.K
  | .pair => z = M.pair (s 0) (s 1)
  | .union => z = M.sUnion (s 0)
  | .power => z = M.power (s 0)
  | .app => z = M.app (s 0) (s 1)
  | .ext => ¬ (M.mem z (s 0) ↔ M.mem z (s 1))
  | .member => M.mem z (s 0) ∧ M.mem (s 1) z
  | .subset => M.mem z (s 0) ∧ ¬ M.mem z (s 1)
  | .induction => M.mem z (s 0) ∧ ¬ M.mem (M.succ z) (s 0)
  | .foundation => M.mem z (s 0) ∧ ∀ t, M.mem t z → ¬ M.mem t (s 0)
  | .application => M.atPair (s 0) (s 1) z ∧ z ≠ s 2
  | .trans => M.mem z (s 0) ∧ ¬ M.sub z (s 0)
  | .hereditary => M.mem z (s 0) ∧ ¬ M.isTrans z
  | .linear => M.mem z (s 0) ∧ ∃ t, M.mem t (s 0) ∧ ¬ (z = t ∨ M.mem z t ∨ M.mem t z)
  | .linear' => M.mem z (s 0) ∧ ¬ (s 1 = z ∨ M.mem (s 1) z ∨ M.mem z (s 1))
  | .graph => M.mem z (s 0) ∧ ¬ ∃ x, M.mem x (s 1) ∧ z = M.ordered x (M.app (s 0) x)
  | .entry => M.mem z (s 1) ∧ s 2 = M.ordered z (M.app (s 0) z)
  | .image => M.mem z (s 1) ∧ ¬ (M.mem (M.app (s 0) z) (s 2) ∧ M.atPair (s 0) z (M.app (s 0) z))
  | .inj => M.mem z (s 1) ∧ ∃ t, M.mem t (s 1) ∧ M.app (s 0) z = M.app (s 0) t ∧ z ≠ t
  | .inj' => M.mem z (s 1) ∧ M.app (s 0) (s 2) = M.app (s 0) z ∧ s 2 ≠ z
  | .missing => M.mem z (s 2) ∧ ¬ ∃ x, M.mem x (s 1) ∧ M.app (s 0) x = z
  | .preimage => M.mem z (s 1) ∧ M.app (s 0) z = s 2
  | .equinum => M.Map z (s 0) (s 1) ∧ M.InjOn z (s 0) ∧ M.Onto z (s 0) (s 1)
  | .ordinal => M.Ordinal z ∧ M.Equinum (s 0) z
  | .smaller => M.mem z (s 0) ∧ M.Equinum z (s 0)
  | .aleph => M.Map z M.omegaOne M.K ∧
      (∀ i j, M.mem i M.omegaOne → M.mem j M.omegaOne →
        (M.mem i j ↔ M.mem (M.app z i) (M.app z j))) ∧
      (∀ c, (M.mem c M.K ∧ M.InfiniteCard c) ↔ ∃ i, M.mem i M.omegaOne ∧ M.app z i = c)
  | .enumerate => M.mem z (s 0) ∧ p.holds M.mem (push (s 1) (push z (fun n => s (n+2))))
  | .badfun => M.mem z (s 0) ∧ ¬ ∃ y, p.holds M.mem (push y (push z (fun n => s (n+1)))) ∧
      ∀ w, p.holds M.mem (push w (push z (fun n => s (n+1)))) → w = y
  | .collision => p.holds M.mem (push z (push (s 0) (fun n => s (n+2)))) ∧ z ≠ s 1
  | .counter => ¬ p.holds M.mem (push z s)
  | .sep => ∀ x, M.mem x z ↔ M.mem x (s 0) ∧ p.holds M.mem (push x (fun n => s (n+1)))
  | .repl => ∀ y, M.mem y z ↔
      ∃ x, M.mem x (s 0) ∧ p.holds M.mem (push y (push x (fun n => s (n+1))))

noncomputable def choose (op : Request) (p : Formula) (s : ℕ → M.obj) : M.obj := by
  classical
  exact if h : ∃ z, req M op p s z then h.choose else M.empty

noncomputable def run : Code → ℕ → M.obj
  | .nil => fun _ => M.empty
  | .cons a b => push (run a 0) (run b)
  | .get op p args => fun _ => choose M op p (run args)

def E := Set.range (fun c => run M c 0)

noncomputable def rep (a : E M) := a.property.choose

theorem rep_ok (a : E M) : run M (rep M a) 0 = a.val := a.property.choose_spec

noncomputable def params (s : ℕ → E M) : ℕ → Code
  | 0 => .nil
  | n+1 => .cons (rep M (s 0)) (params (fun i => s (i+1)) n)

theorem params_ok (s : ℕ → E M) (n : ℕ) :
    Agree n (run M (params M s n)) (fun i => (s i).val) := by
  induction n generalizing s with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rintro (_|i) hi
    · simp only [params,run,push,rep_ok]
    · simpa only [params,run,push] using ih (fun k => s (k+1)) i (Nat.lt_of_succ_lt_succ hi)

theorem wit (op : Request) (p : Formula) (c : Code) (h : ∃ z, req M op p (run M c) z) :
    ∃ z : E M, req M op p (run M c) z.val := by
  refine ⟨⟨_,.get op p c,rfl⟩,?_⟩
  simp only [run,choose,dite_eq_left h]
  exact h.choose_spec

theorem wit3 (op : Request) (a b c : E M) (h : ∃ z,
    req M op .bot (push a.val (push b.val (push c.val (fun _ => M.empty)))) z) :
    ∃ z : E M, req M op .bot (push a.val (push b.val (push c.val (fun _ => M.empty)))) z.val := by
  have eq : run M (.cons (rep M a) (.cons (rep M b) (.cons (rep M c) .nil))) =
      push a.val (push b.val (push c.val (fun _ => M.empty))) := by simp only [run,rep_ok]
  rw [← eq] at h ⊢
  exact wit M op .bot _ h


def zero : E M := ⟨M.empty,.nil,rfl⟩
noncomputable abbrev small : Sets.{u} where
  obj := E M
  mem := fun x y => M.mem x.val y.val
  empty := zero M
  omega := ⟨M.omega,by
    obtain ⟨z,h⟩ := wit3 M .nat (zero M) (zero M) (zero M) ⟨_,rfl⟩
    change z.val = M.omega at h
    exact h ▸ z.property⟩
  omegaOne := ⟨M.omegaOne,by
    obtain ⟨z,h⟩ := wit3 M .first (zero M) (zero M) (zero M) ⟨_,rfl⟩
    change z.val = M.omegaOne at h
    exact h ▸ z.property⟩
  omegaTwo := ⟨M.omegaTwo,by
    obtain ⟨z,h⟩ := wit3 M .second (zero M) (zero M) (zero M) ⟨_,rfl⟩
    change z.val = M.omegaTwo at h
    exact h ▸ z.property⟩
  K := ⟨M.K,by
    obtain ⟨z,h⟩ := wit3 M .high (zero M) (zero M) (zero M) ⟨_,rfl⟩
    change z.val = M.K at h
    exact h ▸ z.property⟩
  pair a b := ⟨M.pair a.val b.val,by
    obtain ⟨z,h⟩ := wit3 M .pair a b (zero M) ⟨_,rfl⟩
    change z.val = M.pair a.val b.val at h
    exact h ▸ z.property⟩
  sUnion a := ⟨M.sUnion a.val,by
    obtain ⟨z,h⟩ := wit3 M .union a (zero M) (zero M) ⟨_,rfl⟩
    change z.val = M.sUnion a.val at h
    exact h ▸ z.property⟩
  power a := ⟨M.power a.val,by
    obtain ⟨z,h⟩ := wit3 M .power a (zero M) (zero M) ⟨_,rfl⟩
    change z.val = M.power a.val at h
    exact h ▸ z.property⟩
  app a b := ⟨M.app a.val b.val,by
    obtain ⟨z,h⟩ := wit3 M .app a b (zero M) ⟨_,rfl⟩
    change z.val = M.app a.val b.val at h
    exact h ▸ z.property⟩

theorem holds (p : Formula) (s : ℕ → E M) :
    p.holds (small M).mem s ↔ p.holds M.mem (fun i => (s i).val) := by
  induction p generalizing s with
  | eq i j => exact ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩
  | mem i j => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp p q ih jh => exact imp_congr (ih s) (jh s)
  | all p ih =>
    have e (x : E M) :
        p.holds (small M).mem (push x s) ↔
        p.holds M.mem (push x.val (fun i => (s i).val)) := by
      apply (ih (push x s)).trans
      rw [show (fun i => (push x s i).val) = push x.val (fun i => (s i).val) by
        funext i; cases i <;> rfl]
    constructor
    · intro h x
      let c := params M s (width p)
      have eq (z : M.obj) := finite M p _ _ (extend (params_ok M s (width p)) z)
      by_contra bad
      obtain ⟨z,hz⟩ := wit M .counter p c ⟨x,fun hx => bad ((eq x).mp hx)⟩
      exact hz ((eq _).mpr ((e z).mp (h z)))
    · exact fun h x => (e x).mpr (h _)

end IU11121.Hull
