import Test512
import ReadCofinal
import StandardModels

/-!
Corollary 5.1.2, ind:test. The source comparison is the actual FS code
from IUWholePrefixClassUpper. The target is isomorphism of first-order
models on ℕ with their usual Borel structure (table_sigma, standardModels).
-/

open FirstOrder
open InvariantsUniversality.Chapter4.Interval
namespace IU.Ch5

noncomputable section

private abbrev comparison (A : InvariantsUniversality.Chapter4.Interval.Code) : Comparison :=
  ⟨A.carrier,A.space,A.rel⟩

private theorem first_jump {L : Language.{0,0}} [Countable L.Symbols] {T : L.Theory}
    (complete : T.IsComplete) (n : ℕ) (many : ¬ Countable (T.CompleteType (Fin n))) :
    Solves (comparison (InvariantsUniversality.Chapter4.Interval.Jump Cantor)) T := by
  obtain ⟨G,hG,h⟩ := Marker.marker T complete n many
  refine ⟨G,hG,fun x y => Iff.trans ?_ (h x y)⟩
  change ((∀ i, ∃ j, x i = y j) ∧ (∀ j, ∃ i, x i = y j)) ↔ Set.range x = Set.range y
  rw [Set.Subset.antisymm_iff,Set.range_subset_iff,Set.range_subset_iff]
  exact and_congr (forall_congr' fun i => exists_congr fun j => eq_comm) Iff.rfl

private theorem available {L : Language.{0,0}} {T : L.Theory}
    {A : InvariantsUniversality.Chapter4.Interval.Code} (h : Solves (comparison A) T) :
    Nonempty (NatModel T) := by
  obtain ⟨f,_⟩ := h
  exact ⟨f A.point⟩

variable {L : Language.{0,0}} [Countable L.Symbols] {T T' : L.Theory}
    {a : Ordinal.{0}} (K : LadderSystem.{0})

/-- The positive-step induction. Every independent choice of positive
cofinal stages in the test works with the fixed FS ladder K. -/
private theorem induction_test (pass : Pass T a) (hc : Countable (Set.Iio a)) :
    Solves (comparison (FS K a)) T := by
  induction pass with
  | one complete n many =>
    rw [show (1 : Ordinal.{0}) = 0 + 1 from (zero_add _).symm,fs_add_one,fs_zero]
    exact first_jump complete n many
  | successor complete C demand _ ih =>
    have h := ih (countableOrdinalDown hc le_self_add)
    have choice := C.chosen (fun i => by cases i; exact available h)
    rw [fs_add_one]
    exact successor_step choice complete demand h
  | @limit _ _ U _ _ _ _ _ _ _ C _ ha b _ lo inc cof _ ih =>
    have h (i : ℕ) := ih i (countableOrdinalDown hc (lo i).le)
    have choice := C.chosen (fun i => available (h i))
    obtain ⟨f,mf,hf⟩ := read_cofinal K ha hc b lo inc cof
    obtain ⟨g,mg,hg⟩ := limit_step (T := U) (R := fun i => comparison (FS K (b i))) choice h
    exact ⟨g ∘ f,mg.comp mf,fun x y => (hf x y).trans (hg (f x) (f y))⟩

/-- Independent-Classes.tex, lines 111–135. For each positive countable
ordinal passing the printed test, J_a Borel reduces to I(T). -/
theorem ind_test (pass : Pass T a) (hc : Countable (Set.Iio a)) :
    ∃ F : (FS K a).carrier → NatModel T, Measurable F ∧
      ∀ x y, (FS K a).rel x y ↔ NatIso (F x) (F y) :=
  induction_test K pass hc

/-- Lines 136–137. Inclusion of the models of any passing complete
extension yields the reduction for the possibly incomplete theory. -/
theorem ind_test_extension (sub : T ⊆ T') (_extension : T'.IsComplete)
    (pass : Pass T' a) (hc : Countable (Set.Iio a)) :
    ∃ F : (FS K a).carrier → NatModel T, Measurable F ∧
      ∀ x y, (FS K a).rel x y ↔ NatIso (F x) (F y) := by
  obtain ⟨f,mf,hf⟩ := ind_test K pass hc
  obtain ⟨g,mg,hg⟩ := include_models sub
  exact ⟨g ∘ f,mg.comp mf,fun x y => (hf x y).trans (hg _ _)⟩

end

#print axioms ind_test
#print axioms ind_test_extension
end IU.Ch5
