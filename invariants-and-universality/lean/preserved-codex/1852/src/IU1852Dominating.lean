import IU1851PrintedCountableSeparation
import Mathlib.SetTheory.Cardinal.Arithmetic

open Set Function Filter
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

/-- Eventual domination on the original Baire space. -/
def EventuallyDominatingFamily (D : Set BaireCode) : Prop :=
  ∀ x : BaireCode, ∃ y ∈ D, ∀ᶠ n in atTop, x n ≤ y n

def dominatingCardinals : Set Cardinal.{0} :=
  (fun D : Set BaireCode => Cardinal.mk ↑D) '' {D | EventuallyDominatingFamily D}

noncomputable def dominatingNumber : Cardinal.{0} := sInf dominatingCardinals

theorem dominatingNumber_isLeast : IsLeast dominatingCardinals dominatingNumber := by
  have h : EventuallyDominatingFamily univ :=
    fun x => ⟨x, mem_univ _, Eventually.of_forall (fun _ => le_rfl)⟩
  have hne : dominatingCardinals.Nonempty := ⟨_, univ, h, rfl⟩
  exact ⟨csInf_mem hne, fun _ hm => csInf_le' hm⟩

/-- The diagonal function exceeds each row of a countable list from
its own index onward. -/
theorem aleph0_lt_dominatingNumber : ℵ₀ < dominatingNumber := by
  classical
  obtain ⟨D,hD,hCard⟩ := dominatingNumber_isLeast.1
  change EventuallyDominatingFamily D at hD
  by_contra! h
  let _ : Countable D := Cardinal.mk_le_aleph0_iff.1 (hCard.trans_le h)
  obtain ⟨y,hy,_⟩ := hD (fun _ => 0)
  let _ : Nonempty D := ⟨⟨y,hy⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat D
  let x (n : ℕ) := (Finset.range (n+1)).sup (fun i => (e i).val n) + 1
  obtain ⟨z,hz,hbd⟩ := hD x
  obtain ⟨i,hi⟩ := he ⟨z,hz⟩
  obtain ⟨n,hn,hle⟩ := ((eventually_ge_atTop i).and hbd).exists
  have h := Finset.le_sup (f := fun j => (e j).val n)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  rw [hi] at h
  exact Nat.not_succ_le_self _ (hle.trans h)

def BaireCompactCover (C : Set (Set BaireCode)) : Prop :=
  C.Nonempty ∧ (∀ F∈C, IsCompact F) ∧ ∀ x : BaireCode, ∃ F∈C, x∈F

/-- Every coordinate image is compact in the discrete naturals and hence
finite. This also supplies a bound when the compact set is empty. -/
theorem baire_compact_pointwise_bound {F : Set BaireCode} (hF : IsCompact F) :
    ∃ y : BaireCode, ∀ x ∈ F, ∀ n, x n ≤ y n := by
  have hb (n : ℕ) : ∃ k, ∀ x ∈ F, x n ≤ k := by
    have hfin : ((fun x : BaireCode => x n) '' F).Finite :=
      isCompact_iff_finite.1 (hF.image (continuous_apply n))
    obtain ⟨k,hk⟩ := hfin.bddAbove
    exact ⟨k,fun x hx => hk ⟨x,hx,rfl⟩⟩
  choose y hy using hb
  exact ⟨y,fun x hx n => hy n x hx⟩

theorem dominatingNumber_le_cover {C : Set (Set BaireCode)} (hC : BaireCompactCover C) :
    dominatingNumber ≤ Cardinal.mk ↑C := by
  have hb (F : C) := baire_compact_pointwise_bound (hC.2.1 F.val F.property)
  choose b hbound using hb
  have hD : EventuallyDominatingFamily (range b) := by
    intro x
    obtain ⟨F,hF,hx⟩ := hC.2.2 x
    let f : C := ⟨F,hF⟩
    exact ⟨b f, mem_range_self f, Eventually.of_forall (hbound f x hx)⟩
  exact (dominatingNumber_isLeast.2 (show Cardinal.mk ↑(range b)∈dominatingCardinals
    from ⟨range b,hD,rfl⟩)).trans (Cardinal.mk_range_le (f := b))

/-- Finite modifications are indexed by a new initial segment of arbitrary
finite length. The tail remains the original dominating function. -/
abbrev InitialSegment := Σ k : ℕ, Fin k → ℕ

def finiteModification (y : BaireCode) (s : InitialSegment) : BaireCode :=
  fun n => if h : n < s.1 then s.2 ⟨n,h⟩ else y n

theorem pointwise_cofinal_finiteModifications {D : Set BaireCode}
    (hD : EventuallyDominatingFamily D) (x : BaireCode) :
    ∃ t : D × InitialSegment, ∀ n, x n ≤ finiteModification t.1.val t.2 n := by
  obtain ⟨y,hy,hev⟩ := hD x
  obtain ⟨k,hk⟩ := eventually_atTop.1 hev
  refine ⟨(⟨y,hy⟩,⟨k,fun i => x i.val⟩),fun n => ?_⟩
  change x n ≤ (if _ : n < k then x n else y n)
  split
  · exact le_rfl
  · rename_i h
    exact hk n (le_of_not_gt h)

def baireBox (y : BaireCode) : Set BaireCode := {x | ∀ n, x n ≤ y n}

theorem isCompact_baireBox (y : BaireCode) : IsCompact (baireBox y) :=
  isCompact_pi_infinite (s := fun n : ℕ => {k : ℕ | k ≤ y n})
    (fun n => (finite_le_nat (y n)).isCompact)

theorem exists_baire_compact_cover :
    ∃ C, BaireCompactCover C ∧ Cardinal.mk ↑C ≤ dominatingNumber := by
  obtain ⟨D,hD,hCard⟩ := dominatingNumber_isLeast.1
  change EventuallyDominatingFamily D at hD
  let box (t : D × InitialSegment) := baireBox (finiteModification t.1.val t.2)
  refine ⟨range box,⟨?_,?_,?_⟩,?_⟩
  · obtain ⟨t,_⟩ := pointwise_cofinal_finiteModifications hD (fun _ => 0)
    exact ⟨box t,mem_range_self t⟩
  · rintro _ ⟨t,rfl⟩
    exact isCompact_baireBox _
  · intro x
    obtain ⟨t,ht⟩ := pointwise_cofinal_finiteModifications hD x
    exact ⟨box t,mem_range_self t,ht⟩
  · apply (Cardinal.mk_range_le (f := box)).trans
    change Cardinal.mk ↑D = dominatingNumber at hCard
    rw [← Cardinal.mul_def, hCard]
    exact (mul_le_mul' le_rfl (Cardinal.mk_le_aleph0 (α := InitialSegment))).trans_eq
      (Cardinal.mul_aleph0_eq aleph0_lt_dominatingNumber.le)

#print axioms dominatingNumber_isLeast
#print axioms aleph0_lt_dominatingNumber
#print axioms baire_compact_pointwise_bound
#print axioms dominatingNumber_le_cover
#print axioms pointwise_cofinal_finiteModifications
#print axioms isCompact_baireBox
#print axioms exists_baire_compact_cover

end InvariantsUniversality.Return.CountableSeparation
