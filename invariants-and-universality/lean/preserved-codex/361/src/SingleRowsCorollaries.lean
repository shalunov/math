import SingleRowsStep

namespace SingleRows
open FirstOrder Filter MeasureTheory
variable {r : Sense} {s : Symmetry} {a : Set ℕ}

/-- The particular assertion of ce:thm:singlerows, with an actual representative. -/
theorem permutation_constant {L : Language.{0,0}} [∀ k, Countable (L.Functions k)]
    [∀ k, Countable (L.Relations k)] {M : Rows → L.Structure ℕ}
    (step : BorelStep r .perm Set.univ) (m : Reading M)
    (inv : ∀ (σ : Equiv.Perm ℕ) (x : Rows), Nonempty (Iso (M x) (M (x ∘ σ))))
    (one : ∀ i : ℕ, ∀ᶠ p in r.pairs, Nonempty (Iso (M p.1) (M (splice {i} p)))) :
    ∃ x₀ : Rows, ∀ᶠ x in r.single, Nonempty (Iso (M x) (M x₀)) :=
  constant_class step m inv one

variable {f : Rows → Tape}

/-- The same exact-mask test on the public relational coordinates. -/
theorem tape_single_rows (step : BorelStep r s a) (hf : Measurable f)
    (inv : Invariant s (fun x y => TapeIso (f x) (f y))) :
    (∀ᶠ p in r.pairs, TapeIso (f p.1) (f (splice a p))) ↔
    ∀ i ∈ a, ∀ᶠ p in r.pairs, TapeIso (f p.1) (f (splice {i} p)) := by
  obtain ⟨L,cf,cr,M,m,c⟩ := tape_reading hf
  have eq : isoRows M = fun x y => TapeIso (f x) (f y) := funext fun x =>
    funext fun y => propext (c x y)
  rw [← eq] at inv
  have h := single_rows step m inv
  rw [eq] at h
  exact h

theorem tape_perm_constant (step : BorelStep r .perm Set.univ) (hf : Measurable f)
    (inv : ∀ (σ : Equiv.Perm ℕ) (x : Rows), TapeIso (f x) (f (x ∘ σ)))
    (one : ∀ i : ℕ, ∀ᶠ p in r.pairs, TapeIso (f p.1) (f (splice {i} p))) :
    ∃ x₀ : Rows, ∀ᶠ x in r.single, TapeIso (f x) (f x₀) := by
  obtain ⟨L,cf,cr,M,m,c⟩ := tape_reading hf
  obtain ⟨x₀,h⟩ := permutation_constant step m (fun σ x => (c _ _).mpr (inv σ x))
    (fun i => (one i).mono fun _ hi => (c _ _).mpr hi)
  exact ⟨x₀,h.mono fun x hx => (c x x₀).mp hx⟩

theorem category_perm (step : BorelStep .category .perm Set.univ) (hf : Measurable f)
    (inv : ∀ (σ : Equiv.Perm ℕ) (x : Rows), TapeIso (f x) (f (x ∘ σ)))
    (one : ∀ i : ℕ, ∀ᶠ p in residual (Rows × Rows), TapeIso (f p.1) (f (splice {i} p))) :
    ∃ x₀ : Rows, ∀ᶠ x in residual Rows, TapeIso (f x) (f x₀) :=
  tape_perm_constant step hf inv one

theorem probability_perm (step : BorelStep .probability .perm Set.univ) (hf : Measurable f)
    (inv : ∀ (σ : Equiv.Perm ℕ) (x : Rows), TapeIso (f x) (f (x ∘ σ)))
    (one : ∀ i : ℕ, ∀ᵐ p ∂fair.prod fair, TapeIso (f p.1) (f (splice {i} p))) :
    ∃ x₀ : Rows, ∀ᵐ x ∂fair, TapeIso (f x) (f x₀) :=
  tape_perm_constant step hf inv one

end SingleRows
