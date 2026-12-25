import Reference
import Mathlib.Data.Quot

/-! Independent-Classes.tex, ind:thm:class, lines 42–50. -/

namespace IU.Ch5

variable {M I : Type}

/-- Restrict the definable equivalence relation to the marked elements of B. -/
def selectedSetoid (T : Theory M I) (B : Set M) :
    Setoid {x : B // T.tag x.val ≠ none} :=
  ⟨fun x y => T.E x.val.val y.val.val, fun _ => T.equiv.refl _,
    fun h => T.equiv.symm h, fun h k => T.equiv.trans h k⟩

/-- One index for every marked class, including all occurrences of a type
of finite multiplicity. -/
def Selected (T : Theory M I) (B : Set M) := Quotient (selectedSetoid T B)

/-- Choosing representatives requires no enumeration hypothesis on B. -/
theorem enumerate (T : Theory M I) (B : Set M) (hc : B.Countable) (he : Elementary T B) :
    ∃ A : Reference T (Selected T B), A.B = B := by
  let R := selectedSetoid T B
  let c (j : Quotient R) := j.out.val.val
  have mark (j : Quotient R) : ∃ i : I, T.tag (c j) = some i := by
    cases h : T.tag (c j) with
    | none => exact (j.out.property h).elim
    | some i => exact ⟨i, rfl⟩
  obtain ⟨lab, hlab⟩ := Classical.axiomOfChoice mark
  refine ⟨⟨B, hc, he, c, lab, fun j => (Quotient.out (s := R) j).val.property,
    hlab, ?_, ?_⟩, rfl⟩
  · intro j k h
    exact (Quotient.out_equiv_out (s := R) (x := j) (y := k)).mp h
  · intro b hb hm
    let x : {y : B // T.tag y.val ≠ none} := ⟨⟨b, hb⟩, hm⟩
    exact ⟨Quotient.mk R x, T.equiv.symm (Quotient.mk_out (s := R) x)⟩

end IU.Ch5

#print axioms IU.Ch5.enumerate
