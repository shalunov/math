import IU254DigitChoice
import Mathlib.SetTheory.Cardinal.Aleph

open Set Function Ordinal
open scoped Cardinal Ordinal

namespace InvariantsUniversality.LeastSupports.IdealField

universe u

variable {X Y : Type*} [MeasurableSpace Y] {J : X → Set (Set Y)} {x : X}

/-- The chain condition on disjoint positive Borel sets at one base
point. The measurable space can also be the relative Borel space. -/
def BorelCCC (J : X → Set (Set Y)) (x : X) : Prop :=
  ∀ A : Set (Set Y), (∀ U ∈ A, MeasurableSet U ∧ U ∉ J x) →
    A.PairwiseDisjoint id → A.Countable

/-- An uncountable family of positive Borel sections contains two
with positive intersection. Take the first uncountable ordinal's
worth of indices and subtract all predecessors at each step. -/
theorem BorelCCC.positive_intersection {I : Type u} [Uncountable I]
    (hc : BorelCCC J x) (hJ : SigmaIdealField J) (F : I → Set Y)
    (hm : ∀ i, MeasurableSet (F i)) (hp : ∀ i, F i ∉ J x) :
    ∃ i j, i ≠ j ∧ F i ∩ F j ∉ J x := by
  classical
  by_contra hn
  let o := (ω₁ : Ordinal.{u})
  have hcard : Cardinal.mk o.ToType ≤ Cardinal.mk I := by
    rw [Cardinal.mk_toType,Ordinal.card_omega,Cardinal.aleph_one_le_iff]
    exact Cardinal.aleph0_lt_mk
  obtain ⟨e⟩ : Nonempty (o.ToType ↪ I) := hcard
  let f (i : Iio o) := e (Ordinal.ToType.mk i)
  have hf : Injective f := e.injective.comp Ordinal.ToType.mk.injective
  have earlier (i : Iio o) : Countable (Iio i) := by
    let g : Iio i → Iio i.val := fun j => ⟨j.val.val,j.property⟩
    have hg : Injective g := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun k : Iio i.val => k.val) h))
    let _ : Countable (Iio i.val) := countable_coe_iff.2
      (Cardinal.countable_Iio_of_lt_omega_one i.property)
    exact hg.countable
  let G (i : Iio o) := F (f i) \ ⋃ j : Iio i, F (f j.val)
  have hmeas (i : Iio o) : MeasurableSet (G i) := by
    let _ := earlier i
    exact (hm _).diff (MeasurableSet.iUnion fun j => hm _)
  have hpos (i : Iio o) : G i ∉ J x := by
    let _ := earlier i
    let A : Option (Iio i) → Set Y
      | none => G i
      | some j => F (f i) ∩ F (f j.val)
    have hcov : F (f i) ⊆ ⋃ j, A j := by
      intro y hy
      by_cases h : y ∈ ⋃ j : Iio i, F (f j.val)
      · obtain ⟨j,hj⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨some j,hy,hj⟩
      · exact mem_iUnion.2 ⟨none,hy,h⟩
    obtain ⟨j,hj⟩ := positive_cover hJ (hp (f i)) A hcov
    cases j with
    | none => exact hj
    | some j =>
      have hne : f i ≠ f j.val := fun h => (ne_of_lt j.property) (hf h).symm
      exact (hn ⟨f i,f j.val,hne,hj⟩).elim
  have hlt {i j : Iio o} (hij : i < j) : Disjoint (G i) (G j) :=
    Set.disjoint_left.2 fun _ hi hj => hj.2 (mem_iUnion.2 ⟨⟨i,hij⟩,hi.1⟩)
  have hd {i j : Iio o} (hij : i ≠ j) : Disjoint (G i) (G j) :=
    (lt_or_gt_of_ne hij).elim hlt (fun h => (hlt h).symm)
  have hcount : (range G).Countable := by
    apply hc _ (forall_mem_range.2 fun i => ⟨hmeas i,hpos i⟩)
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    exact hd (fun h => hne (congrArg G h))
  have hinj : Injective (fun i => (⟨G i,mem_range_self i⟩ : range G)) := by
    intro i j h
    by_contra hij
    have he : G i = G j := congrArg Subtype.val h
    have hempty : G i = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ hy =>
      Set.disjoint_left.1 (hd hij) hy (he ▸ hy)
    exact hpos i (hempty.symm ▸ hJ.empty x)
  let _ : Countable (range G) := countable_coe_iff.2 hcount
  have hc' : Countable (Iio o) := hinj.countable
  have ht : Countable o.ToType := Ordinal.ToType.mk.symm.injective.countable
  have hsmall := Cardinal.mk_le_aleph0_iff.2 ht
  rw [Cardinal.mk_toType,Ordinal.card_omega] at hsmall
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hsmall

/-- The contradiction at a homogeneous Cantor patch with a fixed
failing test uses just this fibre's chain condition. -/
theorem BorelCCC.cantor_positive_intersection (hc : BorelCCC J x)
    (hJ : SigmaIdealField J) (F : (ℕ → Bool) → Set Y)
    (hm : ∀ i, MeasurableSet (F i)) (hp : ∀ i, F i ∉ J x) :
    ∃ i j, i ≠ j ∧ F i ∩ F j ∉ J x := by
  let _ : Uncountable (ℕ → Bool) := by
    apply uncountable_iff_forall_not_surjective.2
    intro g hg
    obtain ⟨k,hk⟩ := hg (fun i => !(g i i))
    have h : g k k = !(g k k) := congrFun hk k
    cases he : g k k <;> rw [he] at h <;> contradiction
  exact hc.positive_intersection hJ F hm hp

#print axioms BorelCCC.positive_intersection
#print axioms BorelCCC.cantor_positive_intersection

end InvariantsUniversality.LeastSupports.IdealField
