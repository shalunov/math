module
public import IU156Words

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.SemigroupTests

variable {E : Set (Word × Word)}

/-- The four restrictions in the semigroup paragraph, each read over all
models. Thus these tests are *derived* from the laws, not new assumptions. -/
def TrivialLaw (E : Set (Word × Word)) : Prop :=
  ∀ (S : Type u) [SemigroupWithZero S], Models E S → ∀ x : S, x = 0

def NullLaw (E : Set (Word × Word)) : Prop :=
  ∀ (S : Type u) [SemigroupWithZero S], Models E S → ∀ x y : S, x * y = 0

def SquareLaw (E : Set (Word × Word)) : Prop :=
  ∀ (S : Type u) [SemigroupWithZero S], Models E S → ∀ x : S, x * x = 0

def CommLaw (E : Set (Word × Word)) : Prop :=
  ∀ (S : Type u) [SemigroupWithZero S], Models E S → ∀ x y : S, x * y = y * x

structure Tests (E : Set (Word × Word)) (T : Type u) [SemigroupWithZero T] : Prop where
  trivial : TrivialLaw.{u} E → ∀ x : T, x = 0
  null : NullLaw.{u} E → ∀ x y : T, x * y = 0
  square : SquareLaw.{u} E → ∀ x : T, x * x = 0
  comm : CommLaw.{u} E → ∀ x y : T, x * y = y * x

inductive Short where
  | zero
  | var (i : ℕ)
  | pair (i j : ℕ)

def Short.eval {S : Type u} [Mul S] [Zero S] (v : ℕ → S) : Short → S
  | .zero => 0
  | .var i => v i
  | .pair i j => v i * v j

def Short.product : Short → Short → Short
  | .var i, .var j => .pair i j
  | _, _ => .zero

def reduce : Word → Short
  | .zero => .zero
  | .var i => .var i
  | .mul p q => (reduce p).product (reduce q)

/-- All products of length at least three evaluate to zero. -/
theorem reduce_eval {S : Type u} [SemigroupWithZero S]
    (h : ∀ x y z : S, x * y * z = 0) (v : ℕ → S) (w : Word) :
    (reduce w).eval v = w.eval v := by
  induction w with
  | zero | var => rfl
  | mul p q ihp ihq =>
    rw [reduce, Word.eval, ← ihp, ← ihq]
    cases reduce p <;> cases reduce q <;>
      simp only [Short.product, Short.eval, mul_zero, zero_mul, ← mul_assoc, h]

def Valid (E : Set (Word × Word)) (p q : Short) : Prop :=
  ∀ (S : Type u) [SemigroupWithZero S], Models E S → ∀ v : ℕ → S, p.eval v = q.eval v

theorem Valid.symm {p q : Short} (h : Valid.{u} E p q) : Valid.{u} E q p :=
  fun S _ hS v => (h S hS v).symm

variable {T : Type u} [SemigroupWithZero T]

theorem pair_zero (ht : Tests E T) (v : ℕ → T) {i j : ℕ}
    (h : Valid.{u} E (.pair i j) .zero) : v i * v j = 0 := by
  by_cases he : i = j
  · subst j
    exact ht.square (fun S _ hS x => h S hS (fun _ => x)) _
  · apply ht.null _ (v i) (v j)
    intro S inst hS x y
    simpa [Short.eval, he] using
      h S hS (fun n => if n = j then y else x)

/-- Set the surplus letters to zero. If the right side uses any extra
letter, the product on the left must vanish on every assignment. -/
theorem missing {i j k l : ℕ}
    (h : Valid.{u} E (.pair i j) (.pair k l))
    (hmiss : ¬ ((k = i ∨ k = j) ∧ (l = i ∨ l = j))) :
    Valid.{u} E (.pair i j) .zero := by
  intro S inst hS v
  have eq := h S hS (fun n => if n = i ∨ n = j then v n else 0)
  by_cases hk : k = i ∨ k = j
  · have hl : ¬ (l = i ∨ l = j) := fun hl => hmiss ⟨hk, hl⟩
    simpa [Short.eval, hl] using eq
  · simpa [Short.eval, hk] using eq

theorem missing_eq (ht : Tests E T) (v : ℕ → T) {i j k l : ℕ}
    (h : Valid.{u} E (.pair i j) (.pair k l))
    (hmiss : ¬ ((k = i ∨ k = j) ∧ (l = i ∨ l = j))) :
    v i * v j = v k * v l := by
  have hz := missing h hmiss
  have hz' : Valid.{u} E (.pair k l) .zero :=
    fun S _ hS a => (h S hS a).symm.trans (hz S hS a)
  exact (pair_zero ht v hz).trans (pair_zero ht v hz').symm

theorem pair_pair (ht : Tests E T) (v : ℕ → T) {i j k l : ℕ}
    (h : Valid.{u} E (.pair i j) (.pair k l)) : v i * v j = v k * v l := by
  by_cases hf : (k = i ∨ k = j) ∧ (l = i ∨ l = j)
  · by_cases hg : (i = k ∨ i = l) ∧ (j = k ∨ j = l)
    · rcases hf with ⟨hk | hk, hl | hl⟩ <;> subst k <;> subst l
      · have he : j = i := hg.2.elim id id
        rw [he]
      · rfl
      · by_cases he : i = j
        · rw [he]
        · apply ht.comm _ (v i) (v j)
          intro S inst hS x y
          simpa [Short.eval, he] using
            h S hS (fun n => if n = j then y else x)
      · have he : i = j := hg.1.elim id id
        rw [he]
    · exact (missing_eq ht v h.symm hg).symm
  · exact missing_eq ht v h hf

theorem var_pair (ht : Tests E T) (v : ℕ → T)
    (hnil : ∀ (S : Type u) [SemigroupWithZero S], Models E S → ∀ x y z : S, x * y * z = 0)
    {i j k : ℕ} (h : Valid.{u} E (.var i) (.pair j k)) : v i = v j * v k := by
  have h0 : TrivialLaw.{u} E := by
    intro S inst hS x
    have hx : x = x * x := h S hS (fun _ => x)
    exact hx.trans ((congrArg (· * x) hx).trans (hnil S hS x x x))
  exact (ht.trivial h0 _).trans (ht.trivial h0 _).symm

theorem short_eq (ht : Tests E T) (v : ℕ → T)
    (hnil : ∀ (S : Type u) [SemigroupWithZero S], Models E S → ∀ x y z : S, x * y * z = 0)
    (p q : Short) (h : Valid.{u} E p q) : p.eval v = q.eval v := by
  cases p <;> cases q
  · rfl
  · exact (ht.trivial (fun S _ hS x => h.symm S hS (fun _ => x)) _).symm
  · exact (pair_zero ht v h.symm).symm
  · exact ht.trivial (fun S _ hS x => h S hS (fun _ => x)) _
  · rename_i i j
    by_cases he : i = j
    · rw [he]
    · have h0 : TrivialLaw.{u} E := by
        intro S inst hS x
        simpa [Short.eval, he] using
          h S hS (fun n => if n = j then 0 else x)
      exact (ht.trivial h0 _).trans (ht.trivial h0 _).symm
  · exact var_pair ht v hnil h
  · exact pair_zero ht v h
  · exact (var_pair ht v hnil h.symm).symm
  · exact pair_pair ht v h

/-- In the triple-zero case these four tests suffice for *all* the original
identities, including those with arbitrary nesting or repeated letters. -/
theorem models_of_tests (ht : Tests E T)
    (hnil : ∀ (S : Type u) [SemigroupWithZero S], Models E S → ∀ x y z : S, x * y * z = 0)
    (hT : ∀ x y z : T, x * y * z = 0) : Models E T := by
  intro e he v
  rw [← reduce_eval hT v e.1, ← reduce_eval hT v e.2]
  apply short_eq ht v hnil
  intro S inst hS w
  rw [reduce_eval (hnil S hS) w e.1, reduce_eval (hnil S hS) w e.2]
  exact hS e he w

#print axioms models_of_tests
end IU.Root.Ch17.JointGroups.Boundary.SemigroupTests
