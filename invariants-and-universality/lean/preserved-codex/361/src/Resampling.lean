import Typical
import Classifier

/-! The fixed-mask use of typical comparison in lines 486–493.
The implication from singleton invisibility to mask invisibility for
the coarser Borel relation is the input from Least-Supports. -/
namespace SingleRows
open FirstOrder Filter MeasureTheory Ordinal
open scoped Classical

abbrev Rows := ℕ → ℕ → Bool

noncomputable def splice (a : Set ℕ) (p : Rows × Rows) : Rows :=
  fun i => if i ∈ a then p.2 i else p.1 i

theorem splice_measurable (a : Set ℕ) : Measurable (splice a) :=
  measurable_pi_iff.mpr fun i => Measurable.ite (MeasurableSet.const (i ∈ a))
    ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply i).comp measurable_fst)

def Invisible (l : Filter (Rows × Rows)) (E : Rows → Rows → Prop) (a : Set ℕ) :=
  ∀ᶠ p in l, E p.1 (splice a p)

variable {L : Language.{0,0}} [∀ k, Countable (L.Functions k)]
  [∀ k, Countable (L.Relations k)] {M : Rows → L.Structure ℕ}

def isoRows (M : Rows → L.Structure ℕ) (x y : Rows) := Nonempty (Iso (M x) (M y))

def testRows (M : Rows → L.Structure ℕ) (ξ : Ordinal.{0}) (x y : Rows) :=
  Agree (M x) (M y) ξ []

/-- Choose the depth after fixing the mask. Every symmetry is inherited
pointwise. Invisibility descends for every singleton. For the chosen mask
the same test reflects invisibility for both filters. -/
theorem masked_comparison (m : Reading M) (a : Set ℕ)
    (μ : Measure (Rows × Rows)) [IsFiniteMeasure μ] :
    ∃ ξ : Ordinal.{0}, ξ < ω₁ ∧
      Equivalence (testRows M ξ) ∧
      MeasurableSet {p : Rows × Rows | testRows M ξ p.1 p.2} ∧
      (∃ F : Rows → (treeLang ℕ (Test L)).Structure ℕ, Reading F ∧
        ∀ x y, testRows M ξ x y ↔ Nonempty (Iso (F x) (F y))) ∧
      (∀ x y, isoRows M x y → testRows M ξ x y) ∧
      (∀ l i, Invisible l (isoRows M) {i} → Invisible l (testRows M ξ) {i}) ∧
      (Invisible (ae μ) (testRows M ξ) a ↔ Invisible (ae μ) (isoRows M) a) ∧
      (Invisible (residual _) (testRows M ξ) a ↔ Invisible (residual _) (isoRows M) a) := by
  let : PolishSpace (ℕ → Bool) := PolishSpace.mk
  let : PolishSpace Rows := PolishSpace.mk
  let : PolishSpace (Rows × Rows) := PolishSpace.mk
  obtain ⟨ξ,hξ,_,S,_,hae,hres,cmp,_⟩ := typical_comparison
    (m.comp measurable_fst) (m.comp (splice_measurable a)) μ
  have hc : (Set.Iic ξ).Countable :=
    (Cardinal.countable_Iio_of_lt_omega_one ((Cardinal.isSuccLimit_omega 1).succ_lt hξ)).mono
      fun β (h : β ≤ ξ) => show β < Order.succ ξ from Order.lt_succ_iff.mpr h
  have reflect (l : Filter (Rows × Rows)) (hl : S ∈ l) :
      Invisible l (testRows M ξ) a ↔ Invisible l (isoRows M) a :=
    eventually_congr (mem_of_superset hl fun p hp => cmp p hp)
  have eq := typeEq_equivalence (L := L) ξ hc
  let f := tables L ∘ M
  exact ⟨ξ,hξ,⟨fun x => eq.refl (f x), fun {x y} => @eq.symm (f x) (f y),
    fun {x y z} => @eq.trans (f x) (f y) (f z)⟩,
    agree_borel (m.comp measurable_fst) (m.comp measurable_snd) ξ hc [],
    ⟨_,classifier_reading ξ hc m,fun x y => (classifies ξ hc (M x) (M y)).symm⟩,
    fun _ _ h => iso_agree h ξ,fun _ _ h => h.mono fun _ hi => iso_agree hi ξ,
    reflect _ hae,reflect _ hres⟩

end SingleRows
