import PosRel
import PosCond

open Set
namespace FD

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]

def Cyl (D : Small X) (E : ∀ i, Setoid (X i)) (S : Set (Q E univ)) : Prop :=
  ∃ n : ℕ, ∃ U : Set (Q E (Iio n)), MeasurableSet (q E ⁻¹' U) ∧
    D.N (Iio n) (q E ⁻¹' U) ∧ S = proj E n ⁻¹' U

def Cover (D : Small X) (E : ∀ i, Setoid (X i)) (S : Set (Q E univ)) : Prop :=
  ∃ C : ℕ → Set (Q E univ), (∀ i, Cyl D E (C i)) ∧ S ⊆ ⋃ i, C i

variable {D : Small X} {E : ∀ i, Setoid (X i)} {S R : Set (Q E univ)}

theorem Cyl.cover (a : Cyl D E S) : Cover D E S :=
  ⟨fun _ => S, fun _ => a, subset_iUnion (fun _ : ℕ => S) 0⟩

theorem Cover.mono (a : Cover D E S) (b : R ⊆ S) : Cover D E R := by
  obtain ⟨C, hc, hs⟩ := a
  exact ⟨C, hc, b.trans hs⟩

theorem Cover.iUnion {ι : Type} [Nonempty ι] [Countable ι] {T : ι → Set (Q E univ)}
    (a : ∀ i, Cover D E (T i)) : Cover D E (⋃ i, T i) := by
  choose C hc hs using a
  obtain ⟨f, hf⟩ := exists_surjective_nat (ι × ℕ)
  refine ⟨fun k => C (f k).1 (f k).2, fun k => hc _ _, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hs i hi)
  obtain ⟨k, hk⟩ := hf (i, j)
  exact mem_iUnion.mpr ⟨k, by rw [hk]; exact hj⟩

theorem Cover.union (a : Cover D E S) (b : Cover D E R) : Cover D E (S ∪ R) := by
  rw [union_eq_iUnion]
  exact Cover.iUnion (by rintro (_ | _); exact b; exact a)

theorem Cover.small (a : Cover D E S) : D.N univ (q E ⁻¹' S) := by
  obtain ⟨C, hc, hs⟩ := a
  apply D.mono (preimage_mono (f := q E) hs)
  rw [preimage_iUnion]
  apply D.union
  intro i
  obtain ⟨n, U, hu, hz, he⟩ := hc i
  rw [he]
  exact (cyl_test D n hu).mpr hz

theorem Small.pair {A : Set ℕ} {U V : Set (Part X A)} (D : Small X)
    (hu : D.N A U) (hv : D.N A V) : D.N A (U ∪ V) := by
  rw [union_eq_iUnion]
  exact D.union (by rintro (_ | _); exact hv; exact hu)

#print axioms Cyl.cover
#print axioms Cover.mono
#print axioms Cover.iUnion
#print axioms Cover.union
#print axioms Cover.small
#print axioms Small.pair
end FD
