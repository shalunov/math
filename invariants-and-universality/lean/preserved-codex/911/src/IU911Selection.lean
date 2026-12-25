import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Sets.VietorisTopology

/-! Theorem 9.1.1, InvariantChoice.tex, lines 1990–1992.
A fixed Borel choice on nonempty compacts and the passage to invariant lists. -/

namespace InvariantsUniversality.OrbitCompact

open Set TopologicalSpace MeasureTheory
open scoped Classical

universe v w

variable {Y : Type w} [TopologicalSpace Y]

/-- Nonempty members of the Vietoris hyperspace, as a measurable subtype. -/
abbrev Filled (Y : Type w) [TopologicalSpace Y] :=
  {K : Compacts Y // (K : Set Y).Nonempty}

local instance compactMeas : MeasurableSpace (Compacts Y) := borel _
local instance compactBorel : BorelSpace (Compacts Y) := ⟨rfl⟩

/-- Discard a basic open set whenever the current compact would stay nonempty. -/
private def trim (U : ℕ → Set Y) (K : Filled Y) : ℕ → Set Y
  | 0 => K.val
  | n+1 => let A := trim U K n
           if (A ∩ (U n)ᶜ).Nonempty then A ∩ (U n)ᶜ else A

private theorem trim_step (U : ℕ → Set Y) (K : Filled Y) (n : ℕ) :
    trim U K (n+1) ⊆ trim U K n := by
  rw [trim]
  split_ifs
  · exact inter_subset_left
  · exact Subset.rfl

private theorem trim_spec {U : ℕ → Set Y} (hU : ∀ n, IsOpen (U n)) (K : Filled Y) (n : ℕ) :
    IsCompact (trim U K n) ∧ (trim U K n).Nonempty := by
  induction n with
  | zero => exact ⟨K.val.isCompact, K.property⟩
  | succ n ih =>
    rw [trim]
    split_ifs with hit
    · exact ⟨ih.1.inter_right (hU n).isClosed_compl, hit⟩
    · exact ih

private theorem trim_hit {U : ℕ → Set Y} (hU : ∀ n, IsOpen (U n)) (n : ℕ)
    {F : Set Y} (hF : IsClosed F) :
    MeasurableSet {K : Filled Y | (trim U K n ∩ F).Nonempty} := by
  induction n generalizing F with
  | zero =>
    exact (Compacts.isClosed_inter_nonempty_of_isClosed hF).measurableSet.preimage
      measurable_subtype_coe
  | succ n ih =>
    have ho := (hU n).isClosed_compl
    let B := {K : Filled Y | (trim U K n ∩ (U n)ᶜ).Nonempty}
    have mB : MeasurableSet B := ih ho
    have eq : {K : Filled Y | (trim U K (n+1) ∩ F).Nonempty} =
        (B ∩ {K | (trim U K n ∩ ((U n)ᶜ ∩ F)).Nonempty}) ∪
        (Bᶜ ∩ {K | (trim U K n ∩ F).Nonempty}) := by
      ext K
      by_cases h : (trim U K n ∩ (U n)ᶜ).Nonempty <;> simp [trim, B, h, inter_assoc]
    rw [eq]
    exact (mB.inter (ih (ho.inter hF))).union (mB.compl.inter (ih hF))

variable [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A single Borel rule on compact sets. The nested compact intersection is
a singleton since a basic open separating two survivors would have been discarded. -/
theorem compact_selector (Y : Type w) [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    ∃ pick : Filled Y → Y, Measurable pick ∧ ∀ K, pick K ∈ K.val := by
  obtain ⟨U, basis⟩ := exists_seq_basis Y
  have hU (n : ℕ) : IsOpen (U n) := basis.isOpen (mem_range_self n)
  have ne (K : Filled Y) : (⋂ n, trim U K n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (trim_step U K) (fun n => (trim_spec hU K n).2) K.val.isCompact
      (fun n => (trim_spec hU K n).1.isClosed)
  choose pick hp using ne
  have unique (K : Filled Y) (y : Y) (hy : ∀ n, y ∈ trim U K n) : pick K = y := by
    by_contra h
    obtain ⟨_, ⟨n, rfl⟩, hx, sub⟩ := basis.exists_subset_of_mem_open
      (show pick K ∈ ({y} : Set Y)ᶜ from h) isClosed_singleton.isOpen_compl
    have hn : (trim U K n ∩ (U n)ᶜ).Nonempty :=
      ⟨y, hy n, fun hy' => sub hy' rfl⟩
    have hh := mem_iInter.mp (hp K) (n+1)
    rw [trim] at hh
    rw [ite_eq_left hn] at hh
    exact hh.2 hx
  refine ⟨pick, measurable_of_isClosed ?_, fun K => mem_iInter.mp (hp K) 0⟩
  intro F hF
  have eq : pick ⁻¹' F = ⋂ n, {K : Filled Y | (trim U K n ∩ F).Nonempty} := by
    ext K
    rw [mem_iInter]
    constructor
    · exact fun h n => ⟨pick K, mem_iInter.mp (hp K) n, h⟩
    · intro h
      obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => trim U K n ∩ F) (fun n => inter_subset_inter (trim_step U K n) Subset.rfl)
        h (K.val.isCompact.inter_right hF)
        (fun n => (trim_spec hU K n).1.isClosed.inter hF)
      change pick K ∈ F
      rw [unique K y fun n => (mem_iInter.mp hy n).1]
      exact (mem_iInter.mp hy 0).2
  rw [eq]
  exact MeasurableSet.iInter fun n => trim_hit hU n hF

/-- Repeat the first nonempty piece at empty indices, then apply the fixed
selector. Neither the first successful index nor the enumeration need be invariant.
Only the range of chosen points depends solely on the range of compact sets.
The domain requires just a measurable space. -/
theorem invariant_list_of_compacts {X : Type v} [MeasurableSpace X]
    (E : X → X → Prop) {P : Set (X × Y)} (ne : ∀ x, (Prod.mk x ⁻¹' P).Nonempty)
    (C : ℕ → X → Compacts Y)
    (mC : ∀ j, @Measurable X (Compacts Y) _ (borel _) (C j))
    (cov : ∀ x, (⋃ j, (C j x : Set Y)) = Prod.mk x ⁻¹' P)
    (inv : ∀ x x', E x x' → range (fun j => C j x) = range (fun j => C j x')) :
    ∃ f : ℕ → X → Y, (∀ j, Measurable (f j)) ∧ (∀ j x, (x, f j x) ∈ P) ∧
      ∀ x x', E x x' → range (fun j => f j x) = range (fun j => f j x') := by
  let ok (j : ℕ) (x : X) := (C j x : Set Y).Nonempty
  have mok (j : ℕ) : MeasurableSet {x | ok j x} := by
    have hm := (Compacts.isOpen_inter_nonempty_of_isOpen
      (isOpen_univ : IsOpen (univ : Set Y))).measurableSet.preimage (mC j)
    simp only [inter_univ] at hm
    exact hm
  have some_ok (x : X) : ∃ j, ok j x := by
    obtain ⟨y, hy⟩ := ne x
    rw [← cov] at hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact ⟨j, y, hj⟩
  let first (x : X) := Nat.find (some_ok x)
  have mfirst : Measurable (fun x => C (first x) x) := Measurable.find mC mok some_ok
  let D (j : ℕ) (x : X) := if ok j x then C j x else C (first x) x
  have mD (j : ℕ) : Measurable (D j) := Measurable.ite (mok j) (mC j) mfirst
  have nD (j : ℕ) (x : X) : (D j x : Set Y).Nonempty := by
    unfold D
    split_ifs with h
    · exact h
    · exact Nat.find_spec (some_ok x)
  let W (j : ℕ) (x : X) : Filled Y := ⟨D j x, nD j x⟩
  have mW (j : ℕ) : Measurable (W j) := (mD j).subtype_mk
  have ran (x : X) : range (fun j => W j x) =
      {K : Filled Y | K.val ∈ range (fun j => C j x)} := by
    ext K
    constructor
    · rintro ⟨j, rfl⟩
      change D j x ∈ range (fun i => C i x)
      unfold D
      split_ifs <;> exact mem_range_self _
    · rintro ⟨j, hj⟩
      change C j x = K.val at hj
      have okj : ok j x := by
        change (C j x : Set Y).Nonempty
        rw [hj]
        exact K.property
      refine ⟨j, Subtype.ext ?_⟩
      change D j x = K.val
      unfold D
      rw [ite_eq_left okj, hj]
  obtain ⟨pick, mp, hp⟩ := compact_selector Y
  refine ⟨fun j x => pick (W j x), fun j => mp.comp (mW j), ?_, ?_⟩
  · intro j x
    have hw : W j x ∈ range (fun i => W i x) := mem_range_self j
    rw [ran] at hw
    obtain ⟨k, hk⟩ := hw
    change C k x = (W j x).val at hk
    change pick (W j x) ∈ Prod.mk x ⁻¹' P
    rw [← cov]
    exact mem_iUnion.mpr ⟨k, by rw [hk]; exact hp _⟩
  · intro x x' he
    change range (pick ∘ (fun j => W j x)) = range (pick ∘ (fun j => W j x'))
    rw [range_comp, range_comp, ran, ran, inv x x' he]

#print axioms trim
#print axioms trim_step
#print axioms trim_spec
#print axioms trim_hit

end InvariantsUniversality.OrbitCompact
