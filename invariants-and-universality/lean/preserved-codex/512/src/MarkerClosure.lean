import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Substructures
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Marker, Lemma 2.8, the uniform enumeration of closures used in the
base step of Independent-Classes.tex, `ind:test`. -/

namespace IU.Ch5.Marker

open FirstOrder FirstOrder.Language Set

abbrev RealCode := ℕ → Bool

variable {K : Type} (n : K → ℕ) (F : ∀ k, (Fin (n k) → RealCode) → RealCode)

/-- Closure under all the listed finitary operations. An operation of arity
zero contributes a constant even to the closure of the empty set. -/
def clF (S : Set RealCode) : Set RealCode :=
  {x | ∀ A : Set RealCode, S ⊆ A →
    (∀ k (y : Fin (n k) → RealCode), (∀ i, y i ∈ A) → F k y ∈ A) → x ∈ A}

theorem subset_clF (S : Set RealCode) : S ⊆ clF n F S :=
  fun _ hx _ hs _ => hs hx

variable [Countable K]

/-- A single countable family of Borel terms works for every seed set.
Restricting a term to its actual variables allows nullary terms, without
choosing a default element of the seed. -/
theorem terms (hF : ∀ k, Measurable (F k)) :
    ∃ (J : Type) (_ : Countable J) (a : J → ℕ)
      (g : ∀ j, (Fin (a j) → RealCode) → RealCode),
      (∀ j, Measurable (g j)) ∧ ∀ S x, x ∈ clF n F S ↔
        ∃ j y, (∀ i, y i ∈ S) ∧ g j y = x := by
  classical
  let L : Language.{0,0} := ⟨fun m => {k : K // n k = m}, fun _ => Empty⟩
  have : Countable (Σ m, L.Functions m) := by
    change Countable (Σ m, {k : K // n k = m})
    infer_instance
  let : L.Structure RealCode :=
    ⟨fun {_} k x => F k.val (x ∘ Fin.cast k.property), fun {_} e => Empty.elim e⟩
  have eq (S : Set RealCode) (x : RealCode) :
      x ∈ clF n F S ↔ x ∈ Substructure.closure L S := by
    rw [Substructure.mem_closure]
    constructor
    · intro h U hs
      exact h U hs (fun k y hy => U.fun_mem (⟨k, rfl⟩ : L.Functions (n k)) y hy)
    · intro h A hs ha
      let U : L.Substructure RealCode :=
        ⟨A, fun {_} k y hy => ha k.val (y ∘ Fin.cast k.property) (fun _ => hy _)⟩
      exact h U hs
  let J := Σ m : ℕ, L.Term (Fin m)
  let g (j : J) (y : Fin j.1 → RealCode) := j.2.realize y
  refine ⟨J, inferInstance, Sigma.fst, g, ?_, ?_⟩
  · rintro ⟨m,t⟩
    change Measurable (fun y : Fin m → RealCode => t.realize y)
    induction t with
    | var i => exact measurable_pi_apply i
    | func k ts ih =>
      exact (hF k.val).comp (Measurable.of_eval fun j => ih (Fin.cast k.property j))
  intro S x
  rw [eq]
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := Substructure.mem_closure_iff_exists_term.mp hx
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin t.varFinset
    let y (i : Fin m) := (e.symm i).val.val
    refine ⟨⟨m, t.restrictVar e⟩, y, fun i => (e.symm i).val.property, ?_⟩
    exact Term.realize_restrictVar (f := e) (v := y) (fun i : S => i.val)
      (fun i => by simp [y])
  · rintro ⟨j, y, hy, rfl⟩
    exact j.2.realize_mem y (fun i => Substructure.subset_closure (hy i))

/-- Evaluating all pairs of a term and a tuple of input indices is a Borel
enumeration of the entire closure. Repetitions in either enumeration are allowed. -/
theorem markerClosure (hF : ∀ k, Measurable (F k)) :
    ∃ ν : (ℕ → RealCode) → ℕ → RealCode, Measurable ν ∧
      ∀ x, range (ν x) = clF n F (range x) := by
  classical
  obtain ⟨J, hj, a, g, hg, h⟩ := terms n F hF
  let D := Σ j, Fin (a j) → ℕ
  have : Nonempty D := by
    let z : RealCode := fun _ => false
    obtain ⟨j, _⟩ := (h univ z).mp (subset_clF n F univ (mem_univ _))
    exact ⟨⟨j, fun _ => 0⟩⟩
  obtain ⟨d, hd⟩ := exists_surjective_nat D
  let ν (x : ℕ → RealCode) (l : ℕ) := g (d l).1 (x ∘ (d l).2)
  refine ⟨ν, Measurable.of_eval fun l => (hg (d l).1).comp
    (Measurable.of_eval fun j => measurable_pi_apply ((d l).2 j)), ?_⟩
  intro x
  ext z
  rw [h]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨(d l).1, x ∘ (d l).2, fun _ => mem_range_self _, rfl⟩
  · rintro ⟨j, y, hy, rfl⟩
    obtain ⟨v, hv⟩ := Classical.axiomOfChoice hy
    obtain ⟨l, hl⟩ := hd ⟨j, v⟩
    refine ⟨l, ?_⟩
    unfold ν
    rw [hl]
    exact congrArg (g j) (show x ∘ v = y from funext hv)

end IU.Ch5.Marker

#print axioms IU.Ch5.Marker.terms
#print axioms IU.Ch5.Marker.markerClosure
