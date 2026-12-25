import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.BaireMeasurable

/-! The only external proposition. All spaces and actions here are independent
of the tower presentation. A relation symbol is numbered separately at each arity. -/
open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter

abbrev Atom := Σ k : ℕ, ℕ × (Fin k → ℕ)
abbrev Table := Atom → Bool

def Preserves (a b : Table) (σ : ℕ → ℕ) :=
  ∀ k i (t : Fin k → ℕ), a ⟨k,i,t⟩ = b ⟨k,i,σ ∘ t⟩

def Iso (a b : Table) : Prop := ∃ σ : Equiv.Perm ℕ, Preserves a b σ

theorem isoEquiv : Equivalence Iso := by
  refine ⟨fun _ => ⟨Equiv.refl _,fun _ _ _ => rfl⟩,?_,?_⟩
  · rintro a b ⟨σ,h⟩
    refine ⟨σ.symm,fun k i t => ?_⟩
    simpa [Function.comp_def] using (h k i (σ.symm ∘ t)).symm
  · rintro a b c ⟨σ,h⟩ ⟨τ,g⟩
    exact ⟨σ.trans τ,fun k i t => (h k i t).trans (g k i (σ ∘ t))⟩

def resampleRows (A : Finset ℕ) (b c : ℕ → ℕ → Bool) :=
  fun i => if i ∈ A then c i else b i

/-- §3.6.1, category only, permutation arm only. -/
def SingleRows : Prop :=
  ∀ f : (ℕ → ℕ → Bool) → Table, Measurable f →
    (∀ x (σ : Equiv.Perm ℕ), Iso (f x) (f (x ∘ σ))) →
    (∀ n : ℕ, ∀ᵇ z : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool),
      Iso (f z.1) (f (resampleRows {n} z.1 z.2))) →
    ∃ a : Table, ∀ᵇ x, Iso (f x) a

def Classifiable {Y : Type} [MeasurableSpace Y] (R : Y → Y → Prop) : Prop :=
  ∃ c : Y → Table, Measurable c ∧ ∀ y z, R y z ↔ Iso (c y) (c z)

end InvariantsUniversality.ShaniFilter
