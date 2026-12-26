import IUWords1075
import Mathlib.Data.Nat.Nth

/-! Enumerate each varying group without repetitions. -/
namespace IU1075.Source
open Filter InvariantsUniversality.JPCube
open scoped Classical Topology
noncomputable section

def names : ℕ → Name := (exists_surjective_nat Name).choose

def first (r : Cantor) (i : ℕ) :=
  ∀ j < i, readName r (names j) ≠ readName r (names i)

theorem hits (r : Cantor) (x : Λ r) : ∃ i, first r i ∧ readName r (names i) = x := by
  have onto : Function.Surjective names := (exists_surjective_nat Name).choose_spec
  have h : ∃ i, readName r (names i) = x := (readName_onto r).comp onto x
  exact ⟨Nat.find h,fun _ lt e => Nat.find_min h lt (e.trans (Nat.find_spec h)), Nat.find_spec h⟩

theorem many (r : Cantor) : (Set.ofPred (first r)).Infinite := by
  intro fin
  apply Set.infinite_univ (α := Λ r)
  refine (fin.image (fun i => readName r (names i))).subset fun x _ => ?_
  obtain ⟨i,h,e⟩ := hits r x
  exact ⟨i,h,e⟩

def index (r : Cantor) := Nat.nth (first r)

theorem first_read (r : Cantor) (i : ℕ) : ∀ᶠ s in 𝓝 r, first s i ↔ first r i := by
  have h : ∀ᶠ s in 𝓝 r, ∀ j ∈ Set.Iio i, readName s (names j) = readName s (names i) ↔
      readName r (names j) = readName r (names i) :=
    (eventually_all_finite (Set.finite_Iio _)).mpr fun _ _ => compare_read _ _ _
  exact h.mono fun _ hs =>
    ⟨fun h j hj e => h j hj ((hs j hj).mpr e), fun h j hj e => h j hj ((hs j hj).mp e)⟩

theorem index_read (r : Cantor) (n : ℕ) : ∀ᶠ s in 𝓝 r, index s n = index r n := by
  let k := index r n
  have h : ∀ᶠ s in 𝓝 r, ∀ j ∈ Finset.range k, first s j ↔ first r j :=
    (eventually_all_finset _).mpr fun _ _ => first_read _ _
  filter_upwards [h, first_read r k] with s hs he
  have ec : Nat.count (first s) k = n := by
    refine Eq.trans ?_ (Nat.count_nth_of_infinite (many r) n)
    change _ = Nat.count (first r) k
    rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    exact congrArg Finset.card (Finset.filter_congr hs)
  have m : first s k := he.mpr (Nat.nth_mem_of_infinite (many r) n)
  exact (congrArg (Nat.nth (first s)) ec.symm).trans (Nat.nth_count m)

def enum (r : Cantor) : ℕ ≃ Λ r :=
  Equiv.ofBijective (fun n => readName r (names (index r n))) (by
    constructor
    · intro i j e
      have h := Nat.nth_mem_of_infinite (many r)
      apply (Nat.nth_strictMono (many r)).injective
      exact le_antisymm (le_of_not_gt fun lt => h i _ lt e.symm)
        (le_of_not_gt fun lt => h j _ lt e)
    · intro x
      obtain ⟨i,h,e⟩ := hits r x
      exact ⟨Nat.count (first r) i, by simpa only [index,Nat.nth_count h]⟩)

theorem enum_apply (r : Cantor) (n : ℕ) : enum r n = readName r (names (index r n)) := rfl

theorem graph_read (r : Cantor) (i j k : ℕ) :
    ∀ᶠ s in 𝓝 r, enum s i * enum s j = enum s k ↔ enum r i * enum r j = enum r k := by
  filter_upwards [index_read r i, index_read r j, index_read r k,
    product_read r (names (index r i)) (names (index r j)) (names (index r k))] with s hi hj hk h
  simpa only [enum_apply,hi,hj,hk] using h

def lookup (r : Cantor) (i k : ℕ) := (enum r).symm ((enum r i)⁻¹ * enum r k)

theorem lookup_spec (r : Cantor) (i j k : ℕ) :
    lookup r i k = j ↔ enum r i * enum r j = enum r k := by
  rw [lookup, Equiv.symm_apply_eq, inv_mul_eq_iff_eq_mul, eq_comm]

theorem lookup_read (r : Cantor) (i k : ℕ) :
    ∀ᶠ s in 𝓝 r, lookup s i k = lookup r i k :=
  (graph_read r i (lookup r i k) k).mono fun _ h =>
    (lookup_spec _ _ _ _).mpr (h.mpr ((lookup_spec _ _ _ _).mp rfl))

end
end IU1075.Source
