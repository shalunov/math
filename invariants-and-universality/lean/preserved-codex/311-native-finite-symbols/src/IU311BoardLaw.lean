import IU311OverlapLayout

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.RowCore InvariantsUniversality.RowPermutation
open InvariantsUniversality.Chapter4.Interval1873Gregory
open IU311FiniteSymbols IU311MarkedBank IU311OrderedWindows IU311OrdinalReadout IU311Omit
open IU311FiniteTests IU311CategoryDock IU311SameBankWitness IU311CrossBank
open scoped Classical IU311FiniteSymbols Topology

namespace IU311BoardLaw

/-- Both ordinary capture directions are imposed on each actual chosen
board, not just on the pairs of finite heads. -/
def IncludedTests {K : Type} (m : K → ℕ) (H : ∀ k, ListObservation (m k)) : Set ValueList :=
  {z | ∀ k (p : Pattern (m k)) (F : Finset ℕ),
    sectionList (residual ValueList) (chartValue H ⟨k,p⟩) F (eraseMarker z) ⊆
      chartValue H ⟨k,p⟩ (eraseMarker z)}

theorem includedTests_residual {K : Type} [Countable K]
    (m : K → ℕ) (H : ∀ k, ListObservation (m k)) :
    IncludedTests m H ∈ residual ValueList := by
  apply eventually_countable_forall.mpr
  intro k
  apply eventually_countable_forall.mpr
  intro p
  have r := actual_rowcore_on_chart (tagIndices p) Subtype.val (fun _ : PUnit => H k)
  have h : ∀ᵇ z : ValueList, ∀ F : Finset ℕ,
      sectionList (residual ValueList) (chartValue H ⟨k,p⟩) F z ⊆ chartValue H ⟨k,p⟩ z := by
    filter_upwards [r.typical] with z hz
    exact fun F => (hz.1 PUnit.unit).included F (fin_head ∅ F)
  exact residual_preimage_of_openQuotientMap eraseMarker_openQuotient h

structure GoodBank {K : Type} (m : K → ℕ) (H : ∀ k, ListObservation (m k))
    {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) : Prop where
  array : ∀ z : ValueList, (∀ j, z ∈ U j) → z ∈ CaptureTests m H ∧ z ∈ IncludedTests m H
  cross : ∀ (i : TestIndex m) (v : Fin (width i) → Cantor), Injective v →
    (∀ j, ∃ a b, B.point a b = v j) → CrossProperty H i (chart i v)

theorem actual_good_bank {J K : Type} [Countable J] [Countable K]
    (n : J → ℕ) (T : J → Type) (d₀ : ∀ j, T j)
    (g : ∀ j, Tuple (n j) → T j) (hg : ∀ j, readable (g j))
    (m : K → ℕ) (H : ∀ k, ListObservation (m k)) :
    ∃ (U : ℕ → Set ValueList) (B : ActualThreeColumnBank U), GoodBank m H B ∧
      (∀ j (s t : Fin (n j) ↪ Xh), shape s = shape t →
        g j (s.trans (embedding (remaining B 0))) = g j (t.trans (embedding (remaining B 0)))) ∧
      (∀ k (s : Fin (m k) ↪ Xh), Disjoint (range (B.point 0))
        ((H k).value (s.trans (embedding (remaining B 0)))).val) := by
  let P := (j : J) × Pattern (n j)
  let inds (p : P) := tagIndices p.2
  let f (p : P) := observation (inds p) Subtype.val (g p.1) (d₀ p.1)
  obtain ⟨d,W,hw,read⟩ := physical_color_bank inds (fun _ => 1) f
    (fun p => observation_countable (inds p) Subtype.val (d₀ p.1) (hg p.1))
    (fun p _ _ h => observation_invariant (inds p) Subtype.val (g p.1) (d₀ p.1) h)
    (fun p a => (observation_measurable_fibers (inds p) Subtype.val (d₀ p.1) a (hg p.1)).baireMeasurableSet)
  have he : ∀ᶠ z : ValueList in residual ValueList, ∀ l, z ∈ W l :=
    eventually_countable_forall.mpr fun l => residual_of_dense_open (hw l).1 (hw l).2
  obtain ⟨U,B,good,raw⟩ := bank_with_finite_and_array_tests width (Tests H) (Tests_residual H)
    (Filter.inter_mem he (Filter.inter_mem (omitTests m H)
      (Filter.inter_mem (captureTests_residual m H) (includedTests_residual m H))))
  let D := remaining B 0
  let e := embedding D
  refine ⟨U,B,⟨fun z hz => (good z hz).2.2,raw⟩,?_,omitOnBank m H B 0 (fun z hz => (good z hz).2.1)⟩
  intro j s t eq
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

structure ActualBoard {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    {n : ℕ} (s : Fin n ↪ Xh) (p : Pattern n) where
  z : ValueList
  inj : Injective z
  good : ∀ j, z ∈ U j
  r : ∀ i : Tag p, rowRange (physicalTail (tagIndices p) 1 z) i =
    columnSupply B 0 (fun i => (s i).val) i.val

theorem actualBoard_exists {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    {n : ℕ} (s : Fin n ↪ Xh) (p : Pattern n) (hp : p.val = shape s) :
    Nonempty (ActualBoard B s p) := by
  let e := tagIndices p
  let S (i : Fin n) := (s i).val
  let zero : Cantor := fun _ => false
  obtain ⟨z,inj,_,good,ranges⟩ := actual_marked_enumeration B 0 S (fun i => (s i).property)
    Subtype.val (tag_named hp) (fun a => a.property.2) Subtype.val_injective
    (fun k => (e (k-1)).1) (schedule_cofinal e 1) (reservedPrefix B 0 zero) (fun _ => ⟨zero,rfl⟩)
  refine ⟨⟨z,inj,good,fun i => ?_⟩⟩
  rw [physicalTail_range]
  exact ranges i

theorem ActualBoard.tail_injective {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U}
    {n : ℕ} {s : Fin n ↪ Xh} {p : Pattern n} (v : ActualBoard B s p) :
    Injective (eraseMarker v.z) := fun _ _ h => Nat.add_left_cancel (v.inj h)

theorem ActualBoard.tail_banked {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U}
    {n : ℕ} {s : Fin n ↪ Xh} {p : Pattern n} (v : ActualBoard B s p) (j : ℕ) :
    ∃ m y, B.point m y = eraseMarker v.z j := by
  let a := (tagIndices p j).1
  have h : eraseMarker v.z j ∈ rowRange (physicalTail (tagIndices p) 1 v.z) a := by
    refine ⟨(tagIndices p j).2,?_⟩
    change v.z (1+(tagIndices p).symm (tagIndices p j)) = v.z (1+j)
    rw [Equiv.symm_apply_apply]
  rw [v.r a] at h
  exact columnSupply_collar B 0 _ h

end IU311BoardLaw

#print axioms IU311BoardLaw.actual_good_bank
#print axioms IU311BoardLaw.actualBoard_exists
#print axioms IU311BoardLaw.ActualBoard.tail_banked
