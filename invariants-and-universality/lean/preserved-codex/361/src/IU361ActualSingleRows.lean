import IU232ActualBorelMasks
import SingleRowsCases

/-! Canonical-Equivalences.tex 477–494, using Least-Supports.tex 693–719. -/
namespace SingleRows
open FirstOrder Filter MeasureTheory
open InvariantsUniversality.PrimeExtension (StructureTape structureIso)
open InvariantsUniversality.PrimeExtension.SingleRows (RowAction expandedBorelStep)
open scoped Classical

/-- The Borel input is used only for the classified fixed-depth relation. -/
theorem actual_borelStep (r : Sense) (s : Symmetry) (a : Set ℕ) : BorelStep r s a := by
  intro Y _ _ f E hf eq graph cls inv one
  let ρ : InvariantsUniversality.PrimeExtension.SingleRows.Reading :=
    match r with
    | .category => .category
    | .probability => .probability
  let σ : InvariantsUniversality.PrimeExtension.SingleRows.Action :=
    match s with
    | .perm => .perm
    | .bits => .bits
  have moves : ∀ x y, RowAction σ x y → E (f x) (f y) := by
    cases s with
    | bits => exact inv
    | perm =>
      intro x y h
      obtain ⟨e,he⟩ := h
      rw [← show x ∘ e = y from funext he]
      exact inv e x
  have singles (i : ℕ) (hi : i ∈ a) : ∀ᶠ p in r.pairs,
      E (f p.1) (f fun j => if j ∈ ({i} : Set ℕ) then p.2 j else p.1 j) := by
    refine (one i hi).mono fun p hp => ?_
    have same : splice {i} p = fun j => if j ∈ ({i} : Set ℕ) then p.2 j else p.1 j := by
      funext j
      by_cases h : j = i <;> simp [splice,h]
    rw [← same]
    exact hp
  have step := expandedBorelStep ρ σ a Y f E hf eq graph cls moves
  cases r <;> exact step singles

variable {L : Language.{0,0}} [∀ k, Countable (L.Functions k)]
  [∀ k, Countable (L.Relations k)] {M : Rows → L.Structure ℕ}

theorem actual_resampling_ideal (r : Sense) (s : Symmetry) (m : Reading M)
    (inv : Invariant s (isoRows M)) :
    {a | Invisible r.pairs (isoRows M) a} =
      𝒫 {i | Invisible r.pairs (isoRows M) {i}} :=
  resampling_ideal (actual_borelStep r s) m inv

theorem actual_single_rows (r : Sense) (s : Symmetry) (a : Set ℕ) (m : Reading M)
    (inv : Invariant s (isoRows M)) :
    Invisible r.pairs (isoRows M) a ↔ ∀ i ∈ a, Invisible r.pairs (isoRows M) {i} := by
  have ls := actual_borelStep r s a
  cases r <;> cases s
  · exact category_perm_mask (h := m) (a := a) ls inv
  · exact category_bits_mask (h := m) (a := a) ls inv
  · exact probability_perm_mask (h := m) (a := a) ls inv
  · exact probability_bits_mask (h := m) (a := a) ls inv

theorem actual_category_constant (m : Reading M)
    (inv : ∀ (σ : Equiv.Perm ℕ) (x : Rows), Nonempty (Iso (M x) (M (x ∘ σ))))
    (one : ∀ i : ℕ, ∀ᶠ p in residual (Rows × Rows), Nonempty (Iso (M p.1) (M (splice {i} p)))) :
    ∃ x₀ : Rows, ∀ᶠ x in residual Rows, Nonempty (Iso (M x) (M x₀)) :=
  permutation_constant (actual_borelStep .category .perm Set.univ) m inv one

theorem actual_probability_constant (m : Reading M)
    (inv : ∀ (σ : Equiv.Perm ℕ) (x : Rows), Nonempty (Iso (M x) (M (x ∘ σ))))
    (one : ∀ i : ℕ, ∀ᵐ p ∂fair.prod fair, Nonempty (Iso (M p.1) (M (splice {i} p)))) :
    ∃ x₀ : Rows, ∀ᵐ x ∂fair, Nonempty (Iso (M x) (M x₀)) :=
  permutation_constant (actual_borelStep .probability .perm Set.univ) m inv one

theorem actual_category_perm_literal (f : Rows → StructureTape) (hf : Measurable f)
    (inv : ∀ (σ : Equiv.Perm ℕ) (x : Rows), structureIso (f x) (f (x ∘ σ)))
    (one : ∀ i : ℕ, ∀ᶠ p in residual (Rows × Rows),
      structureIso (f p.1) (f fun k => if k ∈ ({i} : Set ℕ) then p.2 k else p.1 k)) :
    ∃ x₀ : Rows, ∀ᶠ x in residual Rows, structureIso (f x) (f x₀) :=
  category_perm_literal (actual_borelStep .category .perm Set.univ) f hf inv one

end SingleRows
