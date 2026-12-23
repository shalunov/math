module
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
universe u v

namespace InvariantsUniversality.Coordinates
open scoped Classical
open Submodule Module
noncomputable section

structure StageBasis {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) where
  letters : Set V
  independent : LinearIndepOn K id letters
  spans : Submodule.span K letters = S

theorem StageBasis.letters_subset {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V]
    [Module K V] {S : Submodule K V} (b : StageBasis S) : b.letters ⊆ S :=
  fun _ h => b.spans ▸ subset_span h

def extendStageBasis {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    {S T : Submodule K V} (h : S ≤ T) (b : StageBasis S) : StageBasis T :=
  let be : b.letters ⊆ T := b.letters_subset.trans h
  ⟨b.independent.extend be, b.independent.linearIndepOn_extend be,
   (b.independent.span_extend_eq_span be).trans (span_eq T)⟩

theorem extendStageBasis_keeps {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V]
    [Module K V] {S T : Submodule K V} (h : S ≤ T) (b : StageBasis S) :
    b.letters ⊆ (extendStageBasis h b).letters :=
  b.independent.subset_extend (b.letters_subset.trans h)

def stagedBasis {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    (S : ℕ → Submodule K V) (hmono : Monotone S) (hzero : S 0 = ⊥) : (n : ℕ) → StageBasis (S n)
  | 0 => ⟨∅, linearIndepOn_empty _ _, (span_empty : span K (∅ : Set V) = ⊥).trans hzero.symm⟩
  | n+1 => extendStageBasis (hmono (Nat.le_succ n)) (stagedBasis S hmono hzero n)

theorem stagedBasis_mono {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    (S : ℕ → Submodule K V) (hmono : Monotone S) (hzero : S 0 = ⊥) :
    Monotone (fun n => (stagedBasis S hmono hzero n).letters) :=
  monotone_nat_of_le_succ (fun _ => extendStageBasis_keeps _ _)

def filteredIndex {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    (S : ℕ → Submodule K V) (hmono : Monotone S) (hzero : S 0 = ⊥) : Set V :=
  ⋃ n, (stagedBasis S hmono hzero n).letters

def filteredRank {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : ℕ → Submodule K V} {hmono : Monotone S} {hzero : S 0 = ⊥}
    (i : filteredIndex S hmono hzero) : ℕ :=
  Nat.find (Set.mem_iUnion.mp i.property)

theorem filteredRank_memb {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : ℕ → Submodule K V} {hmono : Monotone S} {hzero : S 0 = ⊥}
    (i : filteredIndex S hmono hzero) :
    i.val ∈ (stagedBasis S hmono hzero (filteredRank i)).letters :=
  Nat.find_spec (Set.mem_iUnion.mp i.property)

theorem filteredRank_pos {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : ℕ → Submodule K V} {hmono : Monotone S} {hzero : S 0 = ⊥}
    (i : filteredIndex S hmono hzero) : 0 < filteredRank i := by
  have hi := filteredRank_memb i
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h] at hi
  exact hi

def fullFilteredBasis {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    (S : ℕ → Submodule K V) (hmono : Monotone S) (hzero : S 0 = ⊥)
    (hex : ∀ x, ∃ n, x ∈ S n) : Basis (filteredIndex S hmono hzero) K V := by
  let B := filteredIndex S hmono hzero
  have hI : LinearIndepOn K id B :=
    linearIndepOn_iUnion_of_directed (stagedBasis_mono S hmono hzero).directed_le
      (fun n => (stagedBasis S hmono hzero n).independent)
  have he : Set.range (fun x : B => id x.val) = B := Subtype.range_coe_subtype
  refine Basis.mk hI ?_
  change ⊤ ≤ span K (Set.range (fun x : B => id x.val))
  rw [he]
  intro x _
  obtain ⟨n, hn⟩ := hex x
  have hc : span K (stagedBasis S hmono hzero n).letters ≤ span K B :=
    span_mono (Set.subset_iUnion (fun j => (stagedBasis S hmono hzero j).letters) n)
  exact hc (((stagedBasis S hmono hzero n).spans).symm ▸ hn)

@[simp] theorem fullFilteredBasis_apply {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V]
    [Module K V] {S : ℕ → Submodule K V} {hmono : Monotone S} {hzero : S 0 = ⊥}
    (hex : ∀ x, ∃ n, x ∈ S n) (i : filteredIndex S hmono hzero) :
    fullFilteredBasis S hmono hzero hex i = i.val :=
  by unfold fullFilteredBasis; exact Basis.mk_apply _ _ _

theorem filteredRepr_high_zero {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V]
    [Module K V] {S : ℕ → Submodule K V} {hmono : Monotone S} {hzero : S 0 = ⊥}
    (hex : ∀ x, ∃ n, x ∈ S n) (i : filteredIndex S hmono hzero)
    {n : ℕ} {x : V} (hx : x ∈ S n) (hi : n < filteredRank i) :
    (fullFilteredBasis S hmono hzero hex).repr x i = 0 := by
  let b := fullFilteredBasis S hmono hzero hex
  let ℓ := b.coord i
  have hspan : S n ≤ ℓ.ker := by
    rw [← (stagedBasis S hmono hzero n).spans]
    apply span_le.mpr
    intro y hy
    let j : filteredIndex S hmono hzero := ⟨y, Set.mem_iUnion.mpr ⟨n,hy⟩⟩
    have hji : j ≠ i := by
      intro e
      exact (Nat.find_min (Set.mem_iUnion.mp i.property) hi) (e ▸ hy)
    have hey : y = b j := (fullFilteredBasis_apply hex j).symm
    rw [hey]
    change b.repr (b j) i = 0
    simp [hji]
  exact hspan hx

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.filteredRepr_high_zero
