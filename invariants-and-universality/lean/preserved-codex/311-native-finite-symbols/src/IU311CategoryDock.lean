import IU311NativeList
import IU211Sections

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.RowCore InvariantsUniversality.RowPermutation
open InvariantsUniversality.Chapter4.Interval1873Gregory
open IU311FiniteSymbols IU311OrderedWindows IU311OrdinalReadout IU311Omit IU311NativeList
open scoped Classical IU311FiniteSymbols Topology

namespace IU311CategoryDock

noncomputable def flatLift {ι : Type} {n : ℕ} (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n))
    (H : ListObservation n) : ValueList → Padded :=
  rowListLift e A H ∘ flattenHomeo e

noncomputable def flatAnswers {ι : Type} {n : ℕ} (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n))
    (H : ListObservation n) : Family :=
  fun z => denote (flatLift e A H z)

theorem flatLift_measurable {ι : Type} {n : ℕ} (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n))
    (H : ListObservation n) : Measurable (flatLift e A H) := by
  let cPair : Countable (ι × ℕ) := Countable.of_equiv ℕ e
  let cTag : Countable ι := Function.Injective.countable (f := fun a : ι => (a,(0 : ℕ)))
    (fun _ _ h => (Prod.mk.inj h).1)
  exact (rowListLift_borel e A H).comp (flattenHomeo e).continuous.measurable

theorem flatAnswers_listed {ι : Type} {n : ℕ} (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n))
    (H : ListObservation n) : Listed (residual ValueList) (flatAnswers e A H) := by
  refine ⟨fun _ => denote_countable _,⟨fun i z => canonicalBank (flatLift e A H z) i,
    canonicalBank_measurable (flatLift_measurable e A H),Eventually.of_forall fun z => ?_⟩⟩
  exact canonicalBank_range (flatLift e A H z)

theorem flatAnswers_invariant {ι : Type} {n : ℕ} (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n))
    (H : ListObservation n) : ByParts (fun i => (e i).1) (flatAnswers e A H) := by
  intro σ h z
  exact rowList_invariant e A H (flat_part_rowRange e z σ h)

theorem flatAnswers_actual {ι : Type} {n : ℕ} (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n))
    (H : ListObservation n) {z : ValueList} {t : Tuple n}
    (h : Presents (packed e A (flattenHomeo e z)) t) : flatAnswers e A H z = (H.value t).val :=
  safeLift_value H h

theorem actual_rowcore_on_chart {ι J : Type} [Countable J] {n : ℕ}
    (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n)) (H : J → ListObservation n) :
    Rowcore (residual ValueList) ∅ (fun j => flatAnswers e A (H j)) :=
  rowcore_perm_category (infinite_partition e) (fun j => flatAnswers_listed e A (H j))
    (fun j => flatAnswers_invariant e A (H j))

def readOptional (x : Cantor) : Option Cantor :=
  if x 0 = true then some (fun i => x (i+1)) else none

theorem readOptional_measurable : Measurable readOptional := by
  apply Measurable.ite
  · exact measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  · exact measurable_some.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (i+1))
  · exact measurable_const

theorem readOptional_missing : readOptional missing = none := rfl

theorem readOptional_tag (w : Cantor) : readOptional (tag w) = some w := rfl

theorem decode_padded_range {k : ℕ → Cantor} {V : Family} {z : ValueList}
    (h : range k = padded V z) : denote (fun i => readOptional (k i)) = V z := by
  ext w
  constructor
  · rintro ⟨i,hi⟩
    have hp : k i ∈ padded V z := h ▸ mem_range_self i
    rcases hp with e | ⟨v,hv,e⟩
    · change readOptional (k i) = some w at hi
      rw [e,readOptional_missing] at hi
      cases hi
    · change readOptional (k i) = some w at hi
      rw [← e,readOptional_tag] at hi
      exact (Option.some.inj hi) ▸ hv
  · intro hw
    have ht : tag w ∈ range k := h.symm ▸ (tag_mem.mpr hw)
    obtain ⟨i,hi⟩ := ht
    refine ⟨i,?_⟩
    change readOptional (k i) = some w
    rw [hi,readOptional_tag]

def finiteHead (F : Finset ℕ) : heads (∅ : Set (Set ℕ)) := ⟨F,fin_head ∅ F⟩

/-- This is the original finite-mark capture on the true Gregory flat input,
not a generic theorem assuming finite capture again. Exact §211 gives all
head witnesses and their simultaneous Borel versions; we recover the literal
un-tagged list using the existing layout. -/
theorem actual_finite_capture_and_head_banks {ι J : Type} [Countable J] {n : ℕ}
    (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n)) (H : J → ListObservation n) :
    ∃ B : J → Finset ℕ → ValueList → Padded,
      (∀ j F, Measurable (B j F) ∧ DependsOn (B j F) (F : Set ℕ)) ∧
      ∀ᵇ z : ValueList, ∀ j,
        (∀ F : Finset ℕ, denote (B j F z) = sectionList (residual ValueList)
          (flatAnswers e A (H j)) F z) ∧
        flatAnswers e A (H j) z = ⋃ F : Finset ℕ, denote (B j F z) := by
  obtain ⟨b,_,mb,_,generic⟩ := (actual_rowcore_on_chart e A H).simultaneous
  let B (j : J) (F : Finset ℕ) (z : ValueList) (i : ℕ) := readOptional (b j (finiteHead F) i z)
  refine ⟨B,fun j F => ⟨?_,?_⟩,?_⟩
  · exact measurable_pi_iff.mpr fun i => readOptional_measurable.comp (mb j (finiteHead F) i).1
  · intro x y eq
    funext i
    exact congrArg readOptional ((mb j (finiteHead F) i).2 eq)
  · filter_upwards [generic] with z hz j
    have headsEq (F : Finset ℕ) : denote (B j F z) = sectionList (residual ValueList)
        (flatAnswers e A (H j)) F z := decode_padded_range (hz.2.2.1 j (finiteHead F))
    refine ⟨headsEq,?_⟩
    ext w
    constructor
    · intro hw
      obtain ⟨F,hF⟩ := mem_iUnion.mp ((hz.1 j).whole ▸ hw : w ∈ ⋃ F : Window,
        piece (residual ValueList) (flatAnswers e A (H j)) F z)
      exact mem_iUnion.mpr ⟨F,(headsEq F).symm ▸ (piece_mem.mp hF).1⟩
    · intro hw
      obtain ⟨F,hF⟩ := mem_iUnion.mp hw
      exact (hz.1 j).included F (fin_head ∅ F) (headsEq F ▸ hF)

end IU311CategoryDock

#print axioms IU311CategoryDock.flatAnswers_actual
#print axioms IU311CategoryDock.actual_rowcore_on_chart
#print axioms IU311CategoryDock.decode_padded_range
#print axioms IU311CategoryDock.actual_finite_capture_and_head_banks

namespace IU311CategoryDock

noncomputable def extendHead (S : Set ℕ) (u : Rows S) : ValueList :=
  (rowSplit S).symm (u,fun _ _ => false)

theorem restrict_extendHead (S : Set ℕ) (u : Rows S) :
    S.domRestrict (extendHead S u) = u :=
  congrArg Prod.fst ((rowSplit S).apply_symm_apply (u,fun _ _ => false))

theorem extendHead_measurable (S : Set ℕ) : Measurable (extendHead S) :=
  (rowSplit S).symm.continuous.measurable.comp (measurable_id.prodMk measurable_const)

theorem headBank_read {S : Set ℕ} {B : ValueList → Padded} (h : DependsOn B S) (x : ValueList) :
    B (extendHead S (S.domRestrict x)) = B x := by
  apply h
  intro i hi
  exact congrFun (restrict_extendHead S (S.domRestrict x)) ⟨i,hi⟩

/-- The witness list really depends on the marked finite values, not
their ambient enumerating board. Its formal head is the literal
conditional list on the actual complementary product. -/
theorem actual_head_versions {ι J : Type} [Countable J] {n : ℕ}
    (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n)) (H : J → ListObservation n) :
    ∃ B : J → ((F : Finset ℕ) → Rows (F : Set ℕ) → Padded),
      (∀ j F, Measurable (B j F)) ∧
      (∀ (j : J) (F : Finset ℕ), ∀ᵇ u : Rows (F : Set ℕ),
        denote (B j F u) =
          literal (F : Set ℕ) (flatAnswers e A (H j)) (residual (Rows ((F : Set ℕ)ᶜ))) u) ∧
      ∀ᵇ z : ValueList, ∀ j,
        flatAnswers e A (H j) z = ⋃ F : Finset ℕ, denote (B j F ((F : Set ℕ).domRestrict z)) := by
  obtain ⟨B,hB,hz⟩ := actual_finite_capture_and_head_banks e A H
  let K (j : J) (F : Finset ℕ) (u : Rows (F : Set ℕ)) := B j F (extendHead F u)
  have eq (j : J) (F : Finset ℕ) (z : ValueList) :
      K j F ((F : Set ℕ).domRestrict z) = B j F z := headBank_read (hB j F).2 z
  refine ⟨K,fun j F => (hB j F).1.comp (extendHead_measurable F),?_,?_⟩
  · intro j F
    let S : Set ℕ := F
    let P (u : Rows S) := denote (K j F u) =
      literal S (flatAnswers e A (H j)) (residual (Rows Sᶜ)) u
    have full : ∀ᵇ z : ValueList, P (S.domRestrict z) := by
      filter_upwards [hz] with z good
      change denote (K j F ((F : Set ℕ).domRestrict z)) =
        literal (F : Set ℕ) (flatAnswers e A (H j)) (residual (Rows ((F : Set ℕ)ᶜ))) ((F : Set ℕ).domRestrict z)
      rw [eq,(good j).1 F,cat_literal]
    have pair : ∀ᵇ p : Rows S × Rows Sᶜ, P p.1 := by
      have h : ∀ᵇ p : Rows S × Rows Sᶜ, P (S.domRestrict ((rowSplit S).symm p)) :=
        residual_preimage_of_openQuotientMap (rowSplit S).symm.isOpenQuotientMap full
      filter_upwards [h] with p hp
      exact (show S.domRestrict ((rowSplit S).symm p) = p.1 from
        congrArg Prod.fst ((rowSplit S).apply_symm_apply p)) ▸ hp
    have sec := eventually_comeager_sections pair
    filter_upwards [sec] with u hu
    obtain ⟨_,h⟩ := (dense_of_mem_residual hu).nonempty
    exact h
  · filter_upwards [hz] with z good j
    simpa only [eq] using (good j).2

end IU311CategoryDock

#print axioms IU311CategoryDock.headBank_read
#print axioms IU311CategoryDock.actual_head_versions
