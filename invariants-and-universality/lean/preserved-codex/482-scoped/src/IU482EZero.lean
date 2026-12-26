import HostStructures
import TauRelations
import Mathlib.Logic.Equiv.Finset

/-!
A Borel presentation of the very E₀ appearing in the DJK embedding.
At each point of the countable universe, the unary predicates give the
bits of one finite modification. All other arities carry constant data.
-/

namespace InvariantsUniversality.Chapter4.HighTargets

open HomogeneousHost

/-- This bijection assigns one element of the diagram to each finite flip. -/
def flipIndex : Finset ℕ ≃ ℕ := Denumerable.eqv (Finset ℕ)

def flipBits (s : Finset ℕ) (x : ℕ → Bool) (n : ℕ) : Bool :=
  if n ∈ s then !(x n) else x n

/-- Translation by a finite set, under symmetric difference. -/
def translateFlip (s : Finset ℕ) : Equiv.Perm (Finset ℕ) :=
  Function.Involutive.toPerm (fun t => (s \ t) ∪ (t \ s)) (by
    intro t
    ext n
    by_cases h : n ∈ s <;> simp [h])

theorem flipBits_translate (s t : Finset ℕ) (x : ℕ → Bool) :
    flipBits (translateFlip s t) (flipBits s x) = flipBits t x := by
  funext n
  change flipBits ((s \ t) ∪ (t \ s)) (flipBits s x) n = _
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp [flipBits, hs, ht]

def eZeroDiagram (x : ℕ → Bool) : Scott.Diagram
  | [i] => flipBits (flipIndex.symm i) x
  | _ => fun _ => false

theorem measurable_eZeroDiagram : Measurable eZeroDiagram := by
  refine measurable_pi_iff.mpr fun t => ?_
  match t with
  | [] => exact measurable_const
  | _ :: _ :: _ => exact measurable_const
  | [i] =>
    refine measurable_pi_iff.mpr fun n => ?_
    exact (measurable_of_countable
      (fun b : Bool => if n ∈ flipIndex.symm i then !b else b)).comp (measurable_pi_apply n)

theorem flipBits_isomorphic (x : ℕ → Bool) (s : Finset ℕ) :
    Scott.Isomorphic (eZeroDiagram x) (eZeroDiagram (flipBits s x)) := by
  refine ⟨flipIndex.permCongr (translateFlip s), ?_⟩
  intro t
  match t with
  | [] => rfl
  | _ :: _ :: _ => rfl
  | [i] =>
    change flipBits (flipIndex.symm i) x =
      flipBits (flipIndex.symm (flipIndex.permCongr (translateFlip s) i)) (flipBits s x)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, flipBits_translate]

theorem finite_diff_iff_diagram (x y : ℕ → Bool) :
    {n | x n ≠ y n}.Finite ↔ Scott.Isomorphic (eZeroDiagram x) (eZeroDiagram y) := by
  constructor
  · intro h
    have eq : flipBits h.toFinset x = y := by
      funext n
      simp only [flipBits, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      cases x n <;> cases y n <;> rfl
    rw [← eq]
    exact flipBits_isomorphic x _
  · rintro ⟨e, he⟩
    let s := flipIndex.symm (e (flipIndex ∅))
    have eq : flipBits (flipIndex.symm (flipIndex ∅)) x = flipBits s y :=
      he [flipIndex ∅]
    rw [Equiv.symm_apply_apply] at eq
    refine s.finite_toSet.subset fun n hn => ?_
    change n ∈ s
    change x n ≠ y n at hn
    by_contra h
    exact hn (by simpa [flipBits, h] using congrFun eq n)

theorem eZero_iff_diagram (x y : ℕ → Bool) :
    TauCeti.eZero x y ↔ Scott.Isomorphic (eZeroDiagram x) (eZeroDiagram y) :=
  TauCeti.eZero_iff_finite.trans (finite_diff_iff_diagram x y)

theorem eZero_classifiable : Scott.Classifiable TauCeti.eZero :=
  ⟨eZeroDiagram, measurable_eZeroDiagram, eZero_iff_diagram⟩

end InvariantsUniversality.Chapter4.HighTargets
