import IUGregoryCanonicalFragmentLanguageCore
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

abbrev Cantor := ℕ → Bool
abbrev ValueList := ℕ → Cantor
abbrev RecordKey := ℕ ⊕ ((ℕ × ℕ) ⊕ ℕ)
abbrev Fragment := (n : ℕ) → ℕ → Formula n
abbrev Assignment := Σ n : ℕ, Fin n → ℕ

def bitTape {D : Type*} (g : D → Cantor) : RelationTape D :=
  fun k l t => k = 1 ∧ ∃ j : Fin k, g (t j) l = true

noncomputable def recordKey : ℕ → RecordKey :=
  Classical.choose (exists_surjective_nat RecordKey)

theorem recordKey_surj : Surjective recordKey :=
  Classical.choose_spec (exists_surjective_nat RecordKey)

noncomputable def assignment : ℕ → Assignment :=
  Classical.choose (exists_surjective_nat Assignment)

theorem assignment_surj : Surjective assignment :=
  Classical.choose_spec (exists_surjective_nat Assignment)

noncomputable def recordRead (P : Fragment) (x : ValueList) {n : ℕ}
    (t : Fin n → ℕ) : RecordKey → Bool
  | .inl m => decide (m = n)
  | .inr (.inl (j,k)) => if h : j < n then x (t ⟨j,h⟩) k else false
  | .inr (.inr l) =>
    decide (indexedRealize (fun x i j => x i = x j)
      (fun x => bitTape x) (P n l) x t)

noncomputable def record (P : Fragment) (x : ValueList) (a : Assignment) : Cantor :=
  fun i => recordRead P x a.2 (recordKey i)

noncomputable def taggedRange (P : Fragment) (x : ValueList) : ValueList :=
  fun i => record P x (assignment i)

theorem recordRealize_borel {n : ℕ} (p : Formula n) (t : Fin n → ℕ) :
    MeasurableSet {x : ValueList | indexedRealize (fun x i j => x i = x j)
      (fun x => bitTape x) p x t} := by
  apply indexedRealize_borel
  · intro i j
    exact measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  · intro k l s
    apply Measurable.setOf
    exact measurable_const.and (Measurable.exists (fun j =>
      show Measurable (fun a : ValueList => a (s j) l = true) from
        (((measurable_pi_apply l : Measurable (fun c : Cantor => c l)).comp
          (measurable_pi_apply (s j) : Measurable (fun a : ValueList => a (s j)))).eq_const true)))

theorem recordRead_measurable (P : Fragment) {n : ℕ} (t : Fin n → ℕ)
    (b : RecordKey) : Measurable (fun x : ValueList => recordRead P x t b) := by
  rcases b with m | ⟨j,k⟩ | l
  · exact measurable_const
  · by_cases h : j < n
    · simp only [recordRead, dite_eq_left h]
      exact (measurable_pi_apply k).comp (measurable_pi_apply (t ⟨j,h⟩))
    · simp only [recordRead, dite_eq_right h]
      exact measurable_const
  · let E : Set ValueList := {x | indexedRealize (fun x i j => x i = x j)
        (fun x => bitTape x) (P n l) x t}
    have hE : MeasurableSet E := recordRealize_borel (P n l) t
    convert (measurable_const.piecewise hE measurable_const :
      Measurable (E.piecewise (fun _ => true) (fun _ => false))) using 1
    funext x
    by_cases hx : x ∈ E <;> simp [recordRead, Set.piecewise, E] at hx ⊢

theorem taggedRange_measurable (P : Fragment) : Measurable (taggedRange P) :=
  measurable_pi_iff.mpr (fun i =>
    measurable_pi_iff.mpr (fun j => recordRead_measurable P (assignment i).2 (recordKey j)))

def oldInclusion {S T : Set Cantor} (h : S ⊆ T) : S → T :=
  fun x => ⟨x.val,h x.property⟩

/-- Exact elementary inclusion for the enumerated infinitary fragment,
all finite tuples, with no equivalence or relabeling of old elements. -/
def ElementaryOn (P : Fragment) (S T : Set Cantor) : Prop :=
  ∃ h : S ⊆ T, ∀ n l (t : Fin n → S),
    (P n l).realize (bitTape Subtype.val) t ↔
      (P n l).realize (bitTape Subtype.val) (oldInclusion h ∘ t)

def listInto (x : ValueList) : ℕ → range x := fun j => ⟨x j, mem_range_self j⟩

theorem listInto_surj (x : ValueList) : Surjective (listInto x) := by
  rintro ⟨a,i,rfl⟩
  exact ⟨i,rfl⟩

theorem indexedRealize_listInto (x : ValueList) {n : ℕ} (p : Formula n)
    (t : Fin n → ℕ) :
    indexedRealize (fun x i j => x i = x j) (fun x => bitTape x) p x t ↔
    p.realize (bitTape Subtype.val) (listInto x ∘ t) := by
  apply indexedRealize_iff_of_surjective _ _ x _ _ (listInto_surj x)
  · intro i j
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · intro k l s
    rfl

theorem record_eq_iff (P : Fragment) (x y : ValueList) {n m : ℕ}
    (t : Fin n → ℕ) (q : Fin m → ℕ) :
    record P x ⟨n,t⟩ = record P y ⟨m,q⟩ ↔
      n = m ∧ ∀ j : RecordKey, recordRead P x t j = recordRead P y q j := by
  constructor
  · intro h
    have point (j : RecordKey) : recordRead P x t j = recordRead P y q j := by
      obtain ⟨i,rfl⟩ := recordKey_surj j
      exact congrFun h i
    have hn := point (.inl n)
    simp only [recordRead, decide_true] at hn
    exact ⟨of_decide_eq_true hn.symm,point⟩
  · rintro ⟨_,h⟩
    funext i
    exact h (recordKey i)

theorem record_tuple_eq (P : Fragment) (x y : ValueList) {n : ℕ}
    (t q : Fin n → ℕ) (h : ∀ j, recordRead P x t j = recordRead P y q j) :
    x ∘ t = y ∘ q := by
  funext i k
  simpa only [recordRead, dite_eq_left i.isLt, Fin.eta, Function.comp_apply] using h (.inr (.inl (i.val,k)))

theorem record_realize_iff (P : Fragment) (x y : ValueList) {n : ℕ}
    (t q : Fin n → ℕ) (h : ∀ j, recordRead P x t j = recordRead P y q j) (l : ℕ) :
    (P n l).realize (bitTape Subtype.val) (listInto x ∘ t) ↔
    (P n l).realize (bitTape Subtype.val) (listInto y ∘ q) := by
  rw [← indexedRealize_listInto, ← indexedRealize_listInto]
  have hh := h (.inr (.inr l))
  simp only [recordRead] at hh
  constructor
  · intro ht
    apply of_decide_eq_true
    rw [← hh]
    exact decide_eq_true ht
  · intro hq
    apply of_decide_eq_true
    rw [hh]
    exact decide_eq_true hq

end InvariantsUniversality.GregoryFragment
