import IUA41Grid
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Countable.Basic

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace IUA41

variable {Z D : Type} [MeasurableSpace Z]

/-- A Borel search through a countable family, with arbitrary behavior
off its Borel domain. -/
theorem scan {I : Type} [Countable I] [Nonempty I] [MeasurableSpace I]
    (P : Z → I → Prop) (hp : ∀ i, MeasurableSet {z | P z i}) :
    ∃ c : Z → I, Measurable c ∧ ∀ z, (∃ i, P z i) → P z (c z) := by
  obtain ⟨e,he⟩ := exists_surjective_nat I
  have ok : ∀ z, ∃ n, (∃ i, P z i) → P z (e n) := by
    intro z
    by_cases h : ∃ i, P z i
    · obtain ⟨i,hi⟩ := h
      obtain ⟨n,rfl⟩ := he i
      exact ⟨n,fun _ => hi⟩
    exact ⟨0,fun g => (h g).elim⟩
  have m : MeasurableSet {z | ∃ i, P z i} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion hp
  exact ⟨fun z => e (Nat.find (ok z)),
    (measurable_of_countable e).comp (measurable_find ok fun n => m.imp (hp (e n))),
    fun z => Nat.find_spec (ok z)⟩

namespace Grid
variable (G : Grid Z D)

/-- A Borel selection of slots, not assumed finite everywhere. -/
structure Cut where
  slots : Z → Set ℕ
  valid : ∀ z i, i ∈ slots z → G.valid z i
  test : ∀ i, MeasurableSet {z | i ∈ slots z}

namespace Cut
variable {G} (S : G.Cut)

def fits (k : ℕ) (z : Z) := ∃ q : Fin k → ℕ, range q = S.slots z

theorem finite_fits {z : Z} (h : (S.slots z).Finite) : ∃ k, S.fits k z := by
  let := h.to_subtype
  obtain ⟨k,⟨f⟩⟩ := Finite.exists_equiv_fin (S.slots z)
  refine ⟨k,fun i => (f.symm i).val, ?_⟩
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact (f.symm j).property
  exact fun hi => ⟨f ⟨i,hi⟩, by simp⟩

theorem test_range {k : ℕ} (q : Fin k → ℕ) :
    MeasurableSet {z | range q = S.slots z} := by
  simp_rw [Set.ext_iff]
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : i ∈ range q
  · simpa only [h, true_iff] using S.test i
  simp only [h, false_iff]
  exact (S.test i).compl

theorem mfits (k : ℕ) : MeasurableSet {z | S.fits k z} := by
  unfold fits
  rw [ofPred_exists]
  exact MeasurableSet.iUnion (fun q => S.test_range q)

theorem choose (k : ℕ) : ∃ c : Z → Fin k → ℕ, Measurable c ∧
    ∀ z, S.fits k z → range (c z) = S.slots z :=
  scan (fun z q => range q = S.slots z) (fun q => S.test_range q)

def list (k : ℕ) := (S.choose k).choose

theorem mlist (k : ℕ) : Measurable (S.list k) := (S.choose k).choose_spec.1

theorem list_range {k : ℕ} {z : Z} (h : S.fits k z) :
    range (S.list k z) = S.slots z := (S.choose k).choose_spec.2 z h

theorem entry {k : ℕ} {z : Z} (h : S.fits k z) (i : Fin k) : S.list k z i ∈ S.slots z :=
  S.list_range h ▸ mem_range_self i

/-- Equality of the selected label sets, irrespective of the local
indices. -/
def maps (x y : Z) := ∀ i ∈ S.slots x, ∃ j ∈ S.slots y, G.name x i = G.name y j
def twin (x y : Z) := S.maps x y ∧ S.maps y x

theorem fits_transfer {x y : Z} (h : S.twin x y) {k : ℕ} (hx : S.fits k x) :
    S.fits k y := by
  choose f hf eq using fun i : Fin k => h.1 _ (S.entry hx i)
  refine ⟨f, Subset.antisymm (range_subset_iff.mpr hf) ?_⟩
  intro j hj
  obtain ⟨i, hi, e⟩ := h.2 j hj
  rw [← S.list_range hx] at hi
  obtain ⟨a, rfl⟩ := hi
  exact ⟨a, G.unique y _ _ (S.valid _ _ (hf a)) (S.valid _ _ hj) ((eq a).symm.trans e.symm)⟩

end Cut
end Grid
end IUA41
