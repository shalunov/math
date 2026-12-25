import IU361ActualSingleRows
import IULargest

/-! Canonical-Equivalences.tex 644–683. Discharge the §3.7.2 premise with §3.6.1. -/
open Set Function Filter Topology
open scoped Classical

namespace InvariantsUniversality.ShaniFilter.Actual

theorem actualSingleRows : InvariantsUniversality.ShaniFilter.SingleRows := by
  intro f hf inv one
  have law (i : ℕ) : ∀ᶠ p in residual (_root_.SingleRows.Rows × _root_.SingleRows.Rows),
      Iso (f p.1) (f fun k => if k ∈ ({i} : Set ℕ) then p.2 k else p.1 k) := by
    refine (one i).mono fun p hp => ?_
    have same : resampleRows {i} p.1 p.2 =
        fun k => if k ∈ ({i} : Set ℕ) then p.2 k else p.1 k := by
      funext k
      by_cases h : k = i <;> simp [resampleRows, h]
    rw [← same]
    exact hp
  obtain ⟨x₀, h₀⟩ := _root_.SingleRows.actual_category_perm_literal f hf (fun σ x => inv x σ) law
  exact ⟨f x₀, h₀⟩

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {R : Y → Y → Prop}

theorem largestClassifiableObservation (n : ℕ) :
    HomB (@Sh n) shRel project ∧
    (∀ {Z : Type} [MeasurableSpace Z] {T : Z → Z → Prop}, Classifiable T →
      ∀ π : X n → Z, HomB E T π → Factors shRel T project π) ∧
    Classifiable (@taggedRel n) ∧
    ∃ f : X n → Tagged n, HomB E taggedRel f ∧ ∀ᵇ x, f x = .inr (project x) :=
  InvariantsUniversality.ShaniFilter.largestClassifiableObservation actualSingleRows n

theorem commonDomain (n : ℕ) :
    ∃ f : X n → Tagged n, HomB E taggedRel f ∧
      ∀ {Z : Type} [MeasurableSpace Z] {T : Z → Z → Prop}, Classifiable T →
      ∀ π : X n → Z, HomB E T π →
        ∃ U : Set (Level n), MeasurableSet U ∧ U ∈ residual (Level n) ∧
        ∃ h : U → Z, HomB (fun p q => shRel p.val q.val) T h ∧
        ∃ G : Set (X n), MeasurableSet G ∧ G ∈ residual (X n) ∧
        ∀ x ∈ G, f x = .inr (project x) ∧ ∃ v : project x ∈ U, T (π x) (h ⟨project x,v⟩) :=
  InvariantsUniversality.ShaniFilter.commonDomain actualSingleRows n

theorem factorSignature {L F : ℕ → Type}
    [∀ k, Countable (L k)] [∀ k, Countable (F k)]
    (c : Y → SignatureCode L F) (hc : Measurable c)
    (h : ∀ y z, R y z ↔ signatureIso (c y) (c z)) {π : X n → Y}
    (hπ : HomB E R π) : Factors shRel R project π :=
  InvariantsUniversality.ShaniFilter.factorSignature actualSingleRows c hc h hπ

theorem largestTwo :
    (Nonempty (Level 0) ∧ Subsingleton (Level 0)) ∧
    (∀ {Z : Type} [MeasurableSpace Z] {T : Z → Z → Prop}, Classifiable T →
      ∀ π : X 0 → Z, HomB E T π → ∃ y, ∀ᵇ x, T (π x) y) ∧
    ∃ p : Level 0, HomB (@E 0) shRel (fun _ => p) ∧ ∀ x : X 0, p = project x :=
  InvariantsUniversality.ShaniFilter.largestTwo actualSingleRows

theorem largestReverse (n : ℕ) :
    StandardBorelSpace (Tagged n) ∧ Equivalence (@taggedRel n) ∧
    MeasurableSet {z : Tagged n × Tagged n | taggedRel z.1 z.2} ∧
    Classifiable (@taggedRel n) ∧
    ∃ f : X n → Tagged n, HomB E taggedRel f ∧ ∀ᵇ x, f x = .inr (project x) :=
  InvariantsUniversality.ShaniFilter.largestReverse n

end InvariantsUniversality.ShaniFilter.Actual
