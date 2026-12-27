import CHReversal

/-! Actual finite names for the scheduled program. The twist sees the
original column order, including the inherited phase denominator. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open Decoration
variable (T : Trees) (e : Tolerances)

abbrev Position (n : ℕ) := Fin (bank T e n).k
def sourceRow (n : ℕ) (j : Row T (n+1)) (z : Position T e n) :=
  input T e n j (finCongr (bank T e n).columns z)

theorem source_formula (n : ℕ) (j : Row T (n+1)) (z : Position T e n) :
    sourceRow T e n j z =
      backRow T e n ((bank T e n).physical (code T (n+1) j) z) := by
  exact congrArg (backRow T e n) ((bank T e n).ordered (code T (n+1) j) z).symm

theorem source_inj (n : ℕ) : Injective (sourceRow T e n) := by
  intro i j h
  apply row_inj T e n
  funext z
  obtain ⟨x,rfl⟩ := (finCongr (bank T e n).columns).surjective z
  exact congrFun h x

theorem reps_two (n : ℕ) : 2 ≤ reps T e n := (Nat.le_add_left _ _).trans (repeats T e n)

def decorated : (n : ℕ) → Row T n → List Letter
  | 0,j => [Sum.inl (finCongr Scale.initial j)]
  | n+1,j => twist n (θ T e n) (bank T e n).c.val (reps T e n)
    fun z => decorated n (sourceRow T e n j z)

theorem decorated_size (n : ℕ) (j : Row T n) :
    (decorated T e n j).length = (θ T e n).q := by
  induction n with
  | zero => rw [decorated]; rfl
  | succ n ih =>
    rw [decorated]
    exact (twist_length (n:=n) (a:=θ T e n) (c:=(bank T e n).c.val)
      (reps_two T e n) (fun z => ih (sourceRow T e n j z))).trans (denom T e n).symm

theorem decorated_inj (n : ℕ) : Injective (decorated T e n) := by
  induction n with
  | zero =>
    intro x y he
    rw [decorated,decorated] at he
    exact (finCongr Scale.initial).injective (Sum.inl.inj (List.cons.inj he).1)
  | succ n ih =>
    intro x y he
    rw [decorated,decorated] at he
    have hh := twist_inj (n:=n) (a:=θ T e n) (c:=(bank T e n).c.val) (l:=reps T e n)
      (reps_two T e n) (fun z => decorated_size T e n (sourceRow T e n x z))
      (fun z => decorated_size T e n (sourceRow T e n y z)) he
    exact source_inj T e n (funext fun z => ih (congrFun hh z))

theorem decorated_birth {n : ℕ} (h : Variable.rank T n+1 ≤ Variable.rank T (n+1))
    (j k : Row T (n+1)) :
    π T h j = π T h k ↔
    ∀ z : Position T e n, Window.central (Scale.p (n+1)) (bank T e n).F.grid.J
      (bank T e n).k z.val → decorated T e n (sourceRow T e n j z) =
        decorated T e n (sourceRow T e n k z) := by
  rw [birth_rule T e h]
  constructor
  · exact fun hh z hz => congrArg _ (hh (finCongr (bank T e n).columns z) hz)
  · intro hh z hz
    obtain ⟨x,rfl⟩ := (finCongr (bank T e n).columns).surjective z
    exact decorated_inj T e n (hh x hz)

end ToralAbC.Nested.Channel
