import IU311MarkingCoordinates
import IU311SameBankWitness

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.RowCore InvariantsUniversality.RowPermutation
open InvariantsUniversality.Chapter4.Interval1873Gregory
open IU311FiniteSymbols IU311MarkedBank IU311OrderedWindows IU311OrdinalReadout IU311Omit
open IU311CategoryDock IU311MarkingCoordinates IU311SameBankWitness
open scoped Classical IU311FiniteSymbols Topology

namespace IU311CrossBank

abbrev OneMark := {p : Finset ℕ × Finset ℕ // p.2 ⊆ p.1}

def large (p : OneMark) : Finset ℕ := p.val.1
def small (p : OneMark) : Finset ℕ := p.val.2

theorem subset (p : OneMark) : ((small p) : Set ℕ) ⊆ (large p) := p.property

abbrev Shared (p : OneMark) : Set ℕ := (small p)
abbrev Private (p : OneMark) : Set ℕ := ((large p) : Set ℕ) \ (small p)

instance (p : OneMark) : Finite (Shared p) := ((small p).finite_toSet).to_subtype
instance (p : OneMark) : Finite (Private p) :=
  ((large p).finite_toSet.subset (sdiff_subset : Private p ⊆ (large p))).to_subtype

instance (p q : OneMark) : Countable (Shared p ≃ Shared q) :=
  Function.Injective.countable (f := fun f : Shared p ≃ Shared q => (f : Shared p → Shared q))
    (fun _ _ h => Equiv.ext (congrFun h))

abbrev PairMark := (p : OneMark) × (q : OneMark) × (Shared p ≃ Shared q)

abbrev ChartIndex {K : Type} (n : K → ℕ) := (k : K) × Pattern (n k)

abbrev TestIndex {K : Type} (n : K → ℕ) :=
  (ChartIndex n × ChartIndex n) × PairMark

abbrev Left {K : Type} {n : K → ℕ} (i : TestIndex n) : ChartIndex n := i.1.1
abbrev Right {K : Type} {n : K → ℕ} (i : TestIndex n) : ChartIndex n := i.1.2

abbrev LP {K : Type} {n : K → ℕ} (i : TestIndex n) : OneMark := i.2.1
abbrev RP {K : Type} {n : K → ℕ} (i : TestIndex n) : OneMark := i.2.2.1

def share {K : Type} {n : K → ℕ} (i : TestIndex n) :
    Rows (Shared (LP i)) ≃ₜ Rows (Shared (RP i)) :=
  Homeomorph.piCongrLeft (Y := fun _ => Cantor) i.2.2.2

noncomputable def width {K : Type} {n : K → ℕ} (i : TestIndex n) : ℕ :=
  Nat.card ((↥(Shared (LP i)) ⊕ ↥(Private (LP i))) ⊕ ↥(Private (RP i)))

noncomputable def chart {K : Type} {n : K → ℕ} (i : TestIndex n) :
    (Fin (width i) → Cantor) ≃ₜ (Rows (Shared (LP i)) × Rows (Private (LP i))) × Rows (Private (RP i)) :=
  finiteMarkedChart _ _ _

noncomputable def chartValue {K : Type} {n : K → ℕ} (H : ∀ k, ListObservation (n k))
    (i : ChartIndex n) : Family := flatAnswers (tagIndices i.2) Subtype.val (H i.1)

def CrossProperty {K : Type} {n : K → ℕ} (H : ∀ k, ListObservation (n k))
    (i : TestIndex n) (p : (Rows (Shared (LP i)) × Rows (Private (LP i))) × Rows (Private (RP i))) : Prop :=
  literal (large (LP i)) (chartValue H (Left i)) (residual (Rows (((large (LP i)) : Set ℕ)ᶜ)))
    (headChart (subset (LP i)) (Homeomorph.refl (Rows (Shared (LP i)))) p.1) ∩
  literal (large (RP i)) (chartValue H (Right i)) (residual (Rows (((large (RP i)) : Set ℕ)ᶜ)))
    (headChart (subset (RP i)) (share i) (p.1.1,p.2)) ⊆
  literal (Shared (LP i)) (chartValue H (Left i)) (residual (Rows (Shared (LP i))ᶜ)) p.1.1 ∩
  literal (Shared (RP i)) (chartValue H (Right i)) (residual (Rows (Shared (RP i))ᶜ)) ((share i) p.1.1)

def Tests {K : Type} {n : K → ℕ} (H : ∀ k, ListObservation (n k))
    (i : TestIndex n) : Set (Fin (width i) → Cantor) :=
  {v | CrossProperty H i (chart i v)}

theorem Tests_residual {K : Type} {n : K → ℕ} (H : ∀ k, ListObservation (n k))
    (i : TestIndex n) : Tests H i ∈ residual (Fin (width i) → Cantor) := by
  change (chart i) ⁻¹' {p | CrossProperty H i p} ∈ residual (Fin (width i) → Cantor)
  apply residual_preimage_of_openQuotientMap (chart i).isOpenQuotientMap
  exact actual_two_chart_literal_crossing
    (tagIndices (Left i).2) Subtype.val (H (Left i).1)
    (tagIndices (Right i).2) Subtype.val (H (Right i).1)
    (large (LP i)) (large (RP i)) (subset (LP i)) (subset (RP i)) (share i)

/-- Installs *every* finite choice of chart, marked slot sets and shared
identification into the very same actual bank as the ordinal, omission
and finite-occurrence tests. The test index has no real parameters. -/
theorem one_bank_all_cross_tests {J K : Type} [Countable J] [Countable K]
    (n : J → ℕ) (T : J → Type) (d₀ : ∀ j, T j)
    (g : ∀ j, Tuple (n j) → T j) (hg : ∀ j, readable (g j))
    (m : K → ℕ) (H : ∀ k, ListObservation (m k)) :
    ∃ (U : ℕ → Set ValueList) (B : ActualThreeColumnBank U),
      (∀ j (s t : Fin (n j) ↪ Xh), shape s = shape t →
        g j (s.trans (embedding (remaining B 0))) = g j (t.trans (embedding (remaining B 0)))) ∧
      (∀ k (s : Fin (m k) ↪ Xh), Disjoint (range (B.point 0))
        ((H k).value (s.trans (embedding (remaining B 0)))).val) ∧
      (∀ k, 0 < m k → ∀ (s : Fin (m k) ↪ Xh) (w : Cantor),
        w ∈ ((H k).value (s.trans (embedding (remaining B 0)))).val →
        HasWindowWitness B (H k) s w) ∧
      ∀ (i : TestIndex m) (v : Fin (width i) → Cantor), Injective v →
        (∀ j, ∃ a b, B.point a b = v j) → CrossProperty H i (chart i v) := by
  exact actual_simultaneous_bank n T d₀ g hg m H width (Tests H) (Tests_residual H)

end IU311CrossBank

#print axioms IU311CrossBank.Tests_residual
#print axioms IU311CrossBank.one_bank_all_cross_tests
