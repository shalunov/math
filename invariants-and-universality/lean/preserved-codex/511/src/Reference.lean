import Framework

namespace IU.Ch5

variable {M I J : Type} {T : Theory M I}

/-- The representatives enumerate all marked classes in B, once each. -/
structure Reference (T : Theory M I) (J : Type) where
  B : Set M
  count : B.Countable
  elem : Elementary T B
  c : J → M
  lab : J → I
  mem : ∀ j, c j ∈ B
  mark : ∀ j, T.tag (c j) = some (lab j)
  distinct : ∀ {j k}, T.E (c j) (c k) → j = k
  cover : ∀ b ∈ B, T.tag b ≠ none → ∃ j, T.E b (c j)

namespace Reference

variable (A : Reference T J)

def rest := {b : M // b ∈ A.B ∧ T.tag b = none}

abbrev Domain := A.rest ⊕ (J × ℕ)

def block : A.Domain → Option J := Sum.elim (fun _ => none) (fun p => some p.1)

def join (f : J → ℕ → M) : A.Domain → M :=
  Sum.elim (fun b => b.val) (fun p => f p.1 p.2)

theorem inside (f : J → ℕ → M) (hf : ∀ j, ClassModel T (A.c j) (f j))
    (u : A.Domain) (j : J) : T.E (A.join f u) (A.c j) ↔ A.block u = some j := by
  rcases u with b | ⟨k,n⟩
  · exact iff_of_false (fun h => nomatch
      (b.property.2.symm.trans ((T.invariant h).trans (A.mark j)))) (by simp [block])
  · have z := (hf k).2.1 n
    constructor
    · intro h
      exact congrArg some (A.distinct (T.equiv.trans (T.equiv.symm z) h))
    · intro h
      cases Option.some.inj h
      exact z

end Reference

end IU.Ch5
