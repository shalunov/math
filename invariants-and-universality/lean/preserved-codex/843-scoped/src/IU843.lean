import PrintedClassBoundingFull843

/-!
# Lemma 8.4.3. Bounding on a set of full classes

This is an ordinary classical proof on the printed carriers. Simultaneous
enumeration uses choice over the quotient. It is separate from the proof
via the single sparse-tree game in the imported module.
-/

open Set Function Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

namespace IU843

/-- For each class, enumerate all values read on its intersection with the
domain. A cover by a sequence also works when the intersection is empty. -/
private theorem fiberBounds {Y : Type*} (q : Tape → QuotientCarrier Y)
    (hc : ∀ y, (q ⁻¹' {y}).Countable) {A : Set Tape} (g : A → Baire) :
    ∃ b : QuotientCarrier Y → Baire, ∀ t : A, BaireEventuallyBelow (g t) (b (q t)) := by
  have cover (y : QuotientCarrier Y) :
      ∃ e : ℕ → Baire, g '' {t : A | q t = y} ⊆ range e := by
    have ct : {t : A | q t = y}.Countable :=
      (hc y).preimage (f := (Subtype.val : A → Tape)) Subtype.val_injective
    exact countable_iff_exists_subset_range.mp (ct.image g)
  choose e he using cover
  refine ⟨fun y n => (Finset.range (n + 1)).sup (fun i => e y i n), ?_⟩
  intro t
  obtain ⟨i, hi⟩ := he (q t) ⟨t, rfl, rfl⟩
  filter_upwards [eventually_ge_atTop i] with n hn
  rw [← hi]
  exact Finset.le_sup (f := fun j => e (q t) j n)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- Every quotient subset is measurable. Thus arbitrary coordinate tails
decrease measurably to the empty set, with no measurability demand on b. -/
private theorem tailCut {Y : Type*} (τ : Measure (QuotientCarrier Y))
    [IsFiniteMeasure τ] (b : QuotientCarrier Y → Baire) (n : ℕ) :
    ∃ k, τ {y | k < b y n} < budget n := by
  let E (k : ℕ) := {y | k < b y n}
  have dec : Antitone E := fun _ _ h _ hy => lt_of_le_of_lt h hy
  have inter : (⋂ k, E k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact lt_irrefl (b y n) (mem_iInter.mp hy (b y n))
  have hz : τ (⋂ k, E k) = 0 := by rw [inter, measure_empty]
  rw [dec.measure_iInter (fun k => (quotient_measurable (E k)).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩] at hz
  apply iInf_lt_iff.mp
  rw [hz]
  exact budget_pos n

/-- One sequence eventually dominates the class bounds outside a single
null set of classes, by the summability of the printed test budgets. -/
private theorem aeBound {Y : Type*} (τ : Measure (QuotientCarrier Y))
    [IsFiniteMeasure τ] (b : QuotientCarrier Y → Baire) :
    ∃ h : Baire, ∀ᵐ y ∂τ, BaireEventuallyBelow (b y) h := by
  choose h hh using tailCut τ b
  refine ⟨h, ?_⟩
  let E (n : ℕ) := {y | h n < b y n}
  have hs : (∑' n, τ (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top budget_tsum_finite (ENNReal.tsum_le_tsum fun n => (hh n).le)
  have hf : ∀ᵐ y ∂τ, {n | y ∈ E n}.Finite := ae_finite_setOfPred_mem hs
  filter_upwards [hf] with y hy
  have ev := hy.eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at ev
  filter_upwards [ev] with n hn
  exact le_of_not_gt hn

/-- Classical strengthening for every finite powerset measure, every
countable-fiber map, every domain, and every Baire-valued read. -/
theorem bounding_of_countable_fibers {Y : Type*} (q : Tape → QuotientCarrier Y)
    (hc : ∀ y, (q ⁻¹' {y}).Countable)
    (τ : Measure (QuotientCarrier Y)) [IsFiniteMeasure τ]
    {A : Set Tape} (g : A → Baire) :
    ∃ h : Baire, ClassSmall q τ
      (Subtype.val '' {t : A | ¬ BaireEventuallyBelow (g t) h}) := by
  obtain ⟨b, hb⟩ := fiberBounds q hc g
  obtain ⟨h, hh⟩ := aeBound τ b
  refine ⟨h, measure_mono_null ?_ (ae_iff.mp hh)⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  intro good
  apply ht
  filter_upwards [hb t, good] with n h₁ h₂
  exact h₁.trans h₂

/-- The printed statement with all standing hypotheses and no game premise. -/
theorem bounding_on_full_classes {Y : Type*}
    (q : Tape → QuotientCarrier Y)
    (hq : Surjective q) (hc : ∀ y, (q ⁻¹' {y}).Countable)
    (τ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure τ]
    (h0 : NoRawHit q τ) {A : Set Tape}
    (g : A → Baire) (hg : Continuous g) :
    ∃ h : Baire, ClassSmall q τ
      (Subtype.val '' {t : A | ¬ BaireEventuallyBelow (g t) h}) := by
  -- These three assumptions belong only to the printed interface.
  exact (fun (_ : Surjective q) (_ : NoRawHit q τ) (_ : Continuous g) =>
    bounding_of_countable_fibers q hc τ g) hq h0 hg

end IU843
