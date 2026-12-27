import VInherited
import IUDecoration

/-! Odometer words and their actual decorated counterparts on the same rows. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

open Decoration
variable (T : Trees) (e : Tolerances)

theorem recurrence (n : ℕ) :
    (angle T e (n+1)).q = (frame T e n).grid.k * ell T e n *
      (angle T e n).q * (angle T e n).q := by
  rw [← k_eq]
  unfold angle phase
  rw [Recipe.recurrence]
  rfl

theorem two (n : ℕ) : 2 ≤ ell T e n := (Nat.le_add_left _ _).trans (late T e n)

def wordLength (tw : Bool) : ℕ → ℕ
  | 0 => 1
  | n+1 => if tw then (angle T e (n+1)).q else
      (frame T e n).grid.k * wordLength tw n

theorem decorated_length (n : ℕ) : wordLength T e true n = (angle T e n).q := by
  cases n with
  | zero => exact (rfl : 1 = Plan.start.q)
  | succ n => exact ite_eq_left rfl

def join (tw : Bool) (n : ℕ) (f : Column T e n → List Letter) : List Letter :=
  if tw then twist n (angle T e n) (frame T e n).grid.c.val (ell T e n) f else cat f

def name (tw : Bool) : (n : ℕ) → Row T n → List Letter
  | 0,j => [Sum.inl (finCongr Scale.initial j)]
  | n+1,j => join T e tw n fun z => name tw n (old T e n j z)

theorem name_length (tw : Bool) (n : ℕ) (j : Row T n) :
    (name T e tw n j).length = wordLength T e tw n := by
  induction n with
  | zero => rw [name,wordLength]; rfl
  | succ n ih =>
    rw [name,wordLength]
    cases tw with
    | false => exact cat_length (fun i => ih (old T e n j i))
    | true =>
      have hh (z : Column T e n) :
          (name T e true n (old T e n j z)).length = (angle T e n).q :=
        (ih _).trans (decorated_length T e n)
      exact (twist_length (n := n) (a := angle T e n) (c := (frame T e n).grid.c.val)
        (two T e n) hh).trans (recurrence T e n).symm

theorem join_injective (tw : Bool) (n : ℕ) {f g : Column T e n → List Letter}
    (hf : ∀ i, (f i).length = wordLength T e tw n)
    (hg : ∀ i, (g i).length = wordLength T e tw n)
    (he : join T e tw n f = join T e tw n g) : f = g := by
  cases tw with
  | false => exact funext (cat_inj hf hg he)
  | true =>
    rw [decorated_length] at hf hg
    exact twist_inj (n := n) (a := angle T e n) (l := ell T e n)
      (c := (frame T e n).grid.c.val) (two T e n) hf hg he

theorem name_inj (tw : Bool) (n : ℕ) : Injective (name T e tw n) := by
  induction n with
  | zero =>
    intro x y h
    rw [name,name] at h
    exact (finCongr Scale.initial).injective (Sum.inl.inj (List.cons.inj h).1)
  | succ n ih =>
    intro x y h
    rw [name,name] at h
    have he := join_injective T e tw n (fun z => name_length T e tw n (old T e n x z))
      (fun z => name_length T e tw n (old T e n y z)) h
    exact old_inj T e n (funext fun z => ih (congrFun he z))

def language (tw : Bool) (n : ℕ) := Set.range (name T e tw n)
def index (tw : Bool) (n : ℕ) : Row T n ≃ language T e tw n :=
  Equiv.ofInjective _ (name_inj T e tw n)
def κ (n : ℕ) : language T e false n ≃ language T e true n :=
  (index T e false n).symm.trans (index T e true n)

theorem κ_read (n : ℕ) (x : Row T n) :
    κ T e n (index T e false n x) = index T e true n x :=
  congrArg (index T e true n) ((index T e false n).symm_apply_apply _)

theorem word_count (tw : Bool) (n : ℕ) :
    Nat.card (language T e tw n) = 2^(4*Scale.E n*(rank T n+1)) := by
  rw [← Nat.card_congr (index T e tw n),Nat.card_fin,pow_mul]
  rfl

end ToralAbC.Nested.Variable
