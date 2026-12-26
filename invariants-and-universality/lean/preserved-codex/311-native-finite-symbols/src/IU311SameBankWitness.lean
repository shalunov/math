import IU311CategoryDock
import IU311FiniteTests

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.RowCore InvariantsUniversality.RowPermutation
open InvariantsUniversality.Chapter4.Interval1873Gregory
open IU311FiniteSymbols IU311MarkedBank IU311OrderedWindows IU311OrdinalReadout
open IU311Omit IU311FiniteTests IU311CategoryDock
open scoped Classical IU311FiniteSymbols Topology

namespace IU311SameBankWitness

def eraseMarker (z : ValueList) : ValueList := fun k => z (1+k)

theorem eraseMarker_openQuotient : IsOpenQuotientMap eraseMarker := by
  change IsOpenQuotientMap (Prod.fst ∘ splitMarker)
  exact isOpenQuotientMap_fst.comp splitMarker.isOpenQuotientMap

def CaptureTests {K : Type} (m : K → ℕ) (H : ∀ k, ListObservation (m k)) : Set ValueList :=
  {z | ∀ k (p : Pattern (m k)) w,
    w ∈ flatAnswers (tagIndices p) Subtype.val (H k) (eraseMarker z) →
    ∃ F : Finset ℕ, w ∈ sectionList (residual ValueList)
      (flatAnswers (tagIndices p) Subtype.val (H k)) F (eraseMarker z)}

theorem captureTests_residual {K : Type} [Countable K]
    (m : K → ℕ) (H : ∀ k, ListObservation (m k)) : CaptureTests m H ∈ residual ValueList := by
  apply eventually_countable_forall.mpr
  intro k
  apply eventually_countable_forall.mpr
  intro p
  exact residual_preimage_of_openQuotientMap eraseMarker_openQuotient
    (cat_part_capture (IU311NativeList.infinite_partition (tagIndices p))
      (flatAnswers_listed (tagIndices p) Subtype.val (H k))
      (flatAnswers_invariant (tagIndices p) Subtype.val (H k)))

def HasWindowWitness {U : ℕ → Set ValueList} {n : ℕ} (B : ActualThreeColumnBank U)
    (H : ListObservation n) (s : Fin n ↪ Xh) (w : Cantor) : Prop :=
    ∃ (p : Pattern n) (z : ValueList) (F : Finset ℕ),
      p.val = shape s ∧ (∀ j, z ∈ U j) ∧
      (∀ a : Tag p, rowRange (physicalTail (tagIndices p) 1 z) a =
        columnSupply B 0 (fun i => (s i).val) a.val) ∧
      w ∈ literal (F : Set ℕ) (flatAnswers (tagIndices p) Subtype.val H)
        (residual (Rows ((F : Set ℕ)ᶜ))) ((F : Set ℕ).domRestrict (eraseMarker z))

theorem actual_occurrence_has_window {K : Type} (m : K → ℕ) (H : ∀ k, ListObservation (m k))
    {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (pull : ∀ z : ValueList, (∀ j, z ∈ U j) → z ∈ CaptureTests m H)
    (k : K) (h : 0 < m k) (s : Fin (m k) ↪ Xh) {w : Cantor}
    (hw : w ∈ ((H k).value (s.trans (embedding (remaining B 0)))).val) :
    HasWindowWitness B (H k) s w := by
  let p : Pattern (m k) := ⟨shape s,pattern_realized s h⟩
  obtain ⟨z,_,good,hr⟩ := tagRowsAt B 0 s p rfl (fun _ => false)
  have actual : flatAnswers (tagIndices p) Subtype.val (H k) (eraseMarker z) =
      ((H k).value (s.trans (embedding (remaining B 0)))).val :=
    flatAnswers_actual _ _ _ (actual_presents B 0 s p rfl _ hr)
  obtain ⟨F,hF⟩ := pull z good k p w (actual.symm ▸ hw)
  exact ⟨p,z,F,rfl,good,hr,cat_literal _ _ _ ▸ hF⟩

/-- One actual bank simultaneously handles ordinary ordinal colors,
one common omitted Cantor set, true finite capture of every label at
every nonempty input arity, and arbitrary prescribed finite-coordinate
residual tests (for the subsequent crossing argument). --/
theorem actual_simultaneous_bank {J K L : Type} [Countable J] [Countable K] [Countable L]
    (n : J → ℕ) (T : J → Type) (d₀ : ∀ j, T j)
    (g : ∀ j, Tuple (n j) → T j) (hg : ∀ j, readable (g j))
    (m : K → ℕ) (H : ∀ k, ListObservation (m k))
    (q : L → ℕ) (G : ∀ l, Set (Fin (q l) → Cantor))
    (hG : ∀ l, G l ∈ residual (Fin (q l) → Cantor)) :
    ∃ (U : ℕ → Set ValueList) (B : ActualThreeColumnBank U),
      (∀ j (s t : Fin (n j) ↪ Xh), shape s = shape t →
        g j (s.trans (embedding (remaining B 0))) = g j (t.trans (embedding (remaining B 0)))) ∧
      (∀ k (s : Fin (m k) ↪ Xh), Disjoint (range (B.point 0))
        ((H k).value (s.trans (embedding (remaining B 0)))).val) ∧
      (∀ k, 0 < m k → ∀ (s : Fin (m k) ↪ Xh) (w : Cantor),
        w ∈ ((H k).value (s.trans (embedding (remaining B 0)))).val →
        HasWindowWitness B (H k) s w) ∧
      ∀ (l : L) (p : Fin (q l) → Cantor), Injective p →
        (∀ i, ∃ a b, B.point a b = p i) → p ∈ G l := by
  let P := (j : J) × Pattern (n j)
  let inds (p : P) := tagIndices p.2
  let f (p : P) := observation (inds p) Subtype.val (g p.1) (d₀ p.1)
  obtain ⟨d,W,hw,read⟩ := physical_color_bank inds (fun _ => 1) f
    (fun p => observation_countable (inds p) Subtype.val (d₀ p.1) (hg p.1))
    (fun p _ _ h => observation_invariant (inds p) Subtype.val (g p.1) (d₀ p.1) h)
    (fun p a => (observation_measurable_fibers (inds p) Subtype.val (d₀ p.1) a (hg p.1)).baireMeasurableSet)
  have he : ∀ᶠ z : ValueList in residual ValueList, ∀ l, z ∈ W l :=
    eventually_countable_forall.mpr fun l => residual_of_dense_open (hw l).1 (hw l).2
  obtain ⟨U,B,good,raw⟩ := bank_with_finite_and_array_tests q G hG
    (Filter.inter_mem he (Filter.inter_mem (omitTests m H) (captureTests_residual m H)))
  let D := remaining B 0
  let e := embedding D
  refine ⟨U,B,?_,omitOnBank m H B 0 (fun z hz => (good z hz).2.1),?_,raw⟩
  · intro j s t eq
    by_cases zero : n j = 0
    · have hst : s = t := by
        apply Function.Embedding.ext
        intro i
        exact Fin.elim0 (zero ▸ i)
      exact congrArg (fun z : Fin (n j) ↪ Xh => g j (z.trans e)) hst
    · let p : P := ⟨j,⟨shape s,pattern_realized s (Nat.pos_of_ne_zero zero)⟩⟩
      have reads (u : Fin (n j) ↪ Xh) (hu : p.2.val = shape u) : g j (u.trans e) = d p := by
        obtain ⟨z,_,hz,hz'⟩ := tagRowsAt B 0 u p.2 hu (fun _ => false)
        exact (answer_of_presents (actual_presents B 0 u p.2 hu _ hz')).symm.trans (read z (good z hz).1 p)
      exact (reads s rfl).trans (reads t eq).symm
  · intro k pos s w hw
    exact actual_occurrence_has_window m H B (fun z hz => (good z hz).2.2) k pos s hw

end IU311SameBankWitness

#print axioms IU311SameBankWitness.captureTests_residual
#print axioms IU311SameBankWitness.actual_occurrence_has_window
#print axioms IU311SameBankWitness.actual_simultaneous_bank
