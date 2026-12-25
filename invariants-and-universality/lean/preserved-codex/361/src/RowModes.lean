import RowLaw
import RowCategory
import RowTapes

namespace SingleRows
open Filter MeasureTheory
noncomputable section

inductive Sense | category | probability
inductive Symmetry | perm | bits

def Sense.single : Sense → Filter Rows
  | .category => residual _
  | .probability => ae fair

def Sense.pairs : Sense → Filter (Rows × Rows)
  | .category => residual _
  | .probability => ae pairLaw

def Invariant (s : Symmetry) (E : Rows → Rows → Prop) : Prop :=
  match s with
  | .perm => ∀ (σ : Equiv.Perm ℕ) (x : Rows), E x (x ∘ σ)
  | .bits => ∀ x y : Rows, (∀ i, {j | x i j ≠ y i j}.Finite) → E x y

theorem Invariant.mono {s : Symmetry} {E F : Rows → Rows → Prop}
    (h : Invariant s E) (sub : ∀ x y, E x y → F x y) : Invariant s F := by
  cases s with
  | perm => exact fun σ x => sub _ _ (h σ x)
  | bits => exact fun x y d => sub _ _ (h x y d)

/-- The only input from §2.3.2, for one reading, one symmetry and one mask. -/
def BorelStep (r : Sense) (s : Symmetry) (a : Set ℕ) : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (f : Rows → Y) (E : Y → Y → Prop),
    Measurable f → Equivalence E → MeasurableSet {p : Y × Y | E p.1 p.2} →
    (∃ c : Y → Tape, Measurable c ∧ ∀ u v, E u v ↔ TapeIso (c u) (c v)) →
    Invariant s (fun x y => E (f x) (f y)) →
    (∀ i ∈ a, Invisible r.pairs (fun x y => E (f x) (f y)) {i}) →
    Invisible r.pairs (fun x y => E (f x) (f y)) a

theorem Sense.section_of_pair (r : Sense) {P : Rows × Rows → Prop}
    (h : ∀ᶠ p in r.pairs, P p) : ∀ᶠ x in r.single, ∀ᶠ y in r.single, P (x,y) := by
  cases r with
  | category => exact residual_section h
  | probability => exact Measure.ae_ae_of_ae_prod (μ := fair) (ν := fair) h

theorem Sense.witness (r : Sense) {P : Rows → Prop} (h : ∀ᶠ x in r.single, P x) :
    ∃ x, P x := by
  cases r with
  | category => exact (dense_of_mem_residual (X := Rows) h).nonempty
  | probability => exact (show ∀ᵐ x ∂fair, P x from h).exists

theorem Sense.splice_tendsto (r : Sense) (a : Set ℕ) :
    Tendsto (splice a) r.pairs r.single := by
  cases r with
  | category => exact residual_splice a
  | probability => exact (fair_splice a).quasiMeasurePreserving.tendsto_ae

/-- Use the same independent bank for both starting points, with no measurability
requirement on E. -/
theorem Sense.down (r : Sense) {E : Rows → Rows → Prop} (e : Equivalence E)
    {a b : Set ℕ} (sub : b ⊆ a) (h : Invisible r.pairs E a) : Invisible r.pairs E b := by
  have good : ∀ᶠ x in r.single, ∀ᶠ z in r.single, E x (splice a (x,z)) :=
    r.section_of_pair (P := fun p => E p.1 (splice a p)) h
  have fst : Tendsto Prod.fst r.pairs r.single := by
    simpa only [show splice ∅ = Prod.fst by funext p i; simp [splice]] using r.splice_tendsto ∅
  filter_upwards [fst.eventually good, (r.splice_tendsto b).eventually good] with p h₁ h₂
  obtain ⟨z,hz,hz'⟩ := r.witness (h₁.and h₂)
  have same : splice a (splice b p,z) = splice a (p.1,z) := by
    funext i
    by_cases hi : i ∈ b
    · simp [splice, sub hi]
    · simp [splice, hi]
  rw [same] at hz'
  exact e.trans hz (e.symm hz')

end
end SingleRows
