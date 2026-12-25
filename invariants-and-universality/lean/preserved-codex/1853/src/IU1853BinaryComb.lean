import IU1853BinaryTypes
import IU1853PairConsequences

open Set Function MeasureTheory TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

variable {N : Type*}

/-- Three colors, with none for membership on neither side. -/
noncomputable def colorOfImage (I : PrintedIdeal N) (A : Set N) : Option Bool := by
  classical
  exact if A ∈ I.carrier then some false else
    if A ∈ (polar I).carrier then some true else none

noncomputable def combColor (I : PrintedIdeal N) (u : BinNode → N)
    (t : ℕ → BinNode) : Option Bool :=
  colorOfImage I (u '' range t)

section Borel

variable [Countable N]

/-- Borel membership tests at each original coordinate give a Borel
three-coloring, with the discrete sigma algebra on the three colors. -/
theorem measurable_colorOfImage {X : Type*} [MeasurableSpace X] (I : PrintedIdeal N)
    (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) (A : X → Set N)
    (hA : ∀ i, MeasurableSet {x | i ∈ A x}) :
    @Measurable X (Option Bool) _ ⊤ (fun x => colorOfImage I (A x)) := by
  classical
  let _ : MeasurableSpace (Option Bool) := ⊤
  let b (x : X) (i : N) : Bool := if i ∈ A x then true else false
  have hmeas : Measurable b := measurable_pi_lambda fun i =>
    Measurable.ite (hA i) measurable_const measurable_const
  have he (x : X) : bitSubset (b x) = A x := by
    ext i
    simp [bitSubset,b]
  have read (J : PrintedIdeal N) (hJ : MeasurableSet (analyticIdealCodes J)) :
      MeasurableSet {x | A x ∈ J.carrier} := by
    have e : {x | A x ∈ J.carrier} = b ⁻¹' analyticIdealCodes J := by
      ext x
      change A x ∈ J.carrier ↔ bitSubset (b x) ∈ J.carrier
      rw [he]
    rw [e]
    exact hJ.preimage hmeas
  obtain ⟨hI,hP⟩ := analytic_pair_borel I hF ha hb
  exact Measurable.ite (read I hI) measurable_const
    (Measurable.ite (read _ hP) measurable_const measurable_const)

/-- The coloring on arbitrary subsets of the tree coded by bits.
On combs its value depends only on the tooth set. -/
theorem measurable_combColor_on_sets (I : PrintedIdeal N) (hF : IsFrechet I)
    (ha : AnalyticSet (analyticIdealCodes I)) (hb : AnalyticSet (analyticIdealCodes (polar I)))
    (u : BinNode → N) :
    @Measurable (BinNode → Bool) (Option Bool) _ ⊤
      (fun a => colorOfImage I (u '' bitSubset a)) := by
  apply measurable_colorOfImage I hF ha hb (fun a => u '' bitSubset a)
  intro i
  have e : {a : BinNode → Bool | i ∈ u '' bitSubset a} =
      ⋃ s : {s : BinNode // u s = i}, {a | a s.val = true} := by
    ext a
    constructor
    · rintro ⟨s,hs,hi⟩
      exact mem_iUnion.2 ⟨⟨s,hi⟩,hs⟩
    · intro h
      obtain ⟨s,hs⟩ := mem_iUnion.1 h
      exact ⟨s.val,hs,s.property⟩
  rw [e]
  refine MeasurableSet.iUnion fun s => ?_
  exact (measurableSet_singleton true).preimage (measurable_pi_apply s.val)

local instance nodeTopology : TopologicalSpace BinNode := ⊥
local instance nodeDiscrete : DiscreteTopology BinNode := ⟨rfl⟩
local instance seqMeasurable : MeasurableSpace (ℕ → BinNode) := borel _
local instance seqBorel : BorelSpace (ℕ → BinNode) := ⟨rfl⟩

/-- Equivalently, on sequences in the product of discrete node spaces
each hit test is a countable union of open coordinate conditions. -/
theorem measurable_combColor (I : PrintedIdeal N) (hF : IsFrechet I)
    (ha : AnalyticSet (analyticIdealCodes I)) (hb : AnalyticSet (analyticIdealCodes (polar I)))
    (u : BinNode → N) :
    @Measurable (ℕ → BinNode) (Option Bool) (borel _) ⊤ (combColor I u) := by
  apply measurable_colorOfImage I hF ha hb (fun t => u '' range t)
  intro i
  have e : {t : ℕ → BinNode | i ∈ u '' range t} =
      ⋃ n : ℕ, {t | u (t n) = i} := by
    ext t
    constructor
    · rintro ⟨_,⟨n,rfl⟩,hi⟩
      exact mem_iUnion.2 ⟨n,hi⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.1 h
      exact ⟨t n,mem_range_self n,hn⟩
  rw [e]
  apply IsOpen.measurableSet
  exact isOpen_iUnion fun n =>
    (isOpen_discrete {s : BinNode | u s = i}).preimage
      (continuous_apply (A := fun _ : ℕ => BinNode) n)

end Borel

def HomogeneousSubtree (I : PrintedIdeal N) (u : BinNode → N) (φ : BinNode → BinNode) : Prop :=
  Injective φ ∧ PreservesDirections φ ∧
    ∃ c, ∀ t, IsZeroOneComb t → range t ⊆ range φ → combColor I u t = c

theorem zeroOneComb_subsequence {t : ℕ → BinNode} (h : IsZeroOneComb t)
    {k : ℕ → ℕ} (hk : StrictMono k) : IsZeroOneComb (t ∘ k) := by
  obtain ⟨s,hs,hst⟩ := h
  have pref {i j : ℕ} (hij : i ≤ j) : s i <+: s j := by
    induction j, hij using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ j _ ih => exact ih.trans ((List.prefix_append _ _).trans (hs j))
  have hstep (n : ℕ) : s (k n + 1) <+: s (k (n+1)) :=
    pref (hk (Nat.lt_succ_self n))
  exact ⟨s ∘ k,fun n => (hs (k n)).trans (hstep n),fun n =>
    ⟨(hst (k n)).1,(hst (k n)).2.trans_le (hstep n).length_le⟩⟩

theorem comb_image_infinite {I : PrintedIdeal N} {u : BinNode → N} (hu : IsGapInjection I u)
    {t : ℕ → BinNode} (ht : IsZeroOneComb t) : (u '' range t).Infinite := by
  obtain ⟨s,_,hst⟩ := ht
  have hm : StrictMono (fun n => (t n).length) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (hst n).2.trans_le (((List.prefix_append _ _).trans (hst (n+1)).1).length_le)
  have hi : Injective t := fun _ _ he => hm.injective (congrArg List.length he)
  exact (infinite_image_iff hu.1.injOn).2 (infinite_range_of_injective hi)

/-- On true combs the first two colors cannot overlap. -/
theorem combColor_some_iff {I : PrintedIdeal N} {u : BinNode → N} (hu : IsGapInjection I u)
    {t : ℕ → BinNode} (ht : IsZeroOneComb t) (j : Bool) :
    combColor I u t = some j ↔ u '' range t ∈ (gapSide I j).carrier := by
  classical
  have hdis : u '' range t ∈ I.carrier → u '' range t ∉ (polar I).carrier := by
    intro ha hb
    have hf := hb _ ha
    rw [inter_self] at hf
    exact comb_image_infinite hu ht hf
  by_cases ha : u '' range t ∈ I.carrier
  · cases j <;> simp [combColor,colorOfImage,gapSide,ha,hdis ha]
  · cases j <;> simp [combColor,colorOfImage,gapSide,ha]

/-- If a comb misses the first ideal, thin it in increasing order to
one whose image belongs to the orthogonal of that same ideal. -/
theorem thin_comb_to_polar {I : PrintedIdeal N} (hF : IsFrechet I)
    {u : BinNode → N} {t : ℕ → BinNode} (ht : IsZeroOneComb t)
    (hMiss : u '' range t ∉ I.carrier) :
    ∃ v, IsZeroOneComb v ∧ range v ⊆ range t ∧ u '' range v ∈ (polar I).carrier := by
  obtain ⟨B,hB,hP,hInf⟩ := exists_infinite_orthogonal_subset I hF hMiss
  have hunb (n : ℕ) : ∃ m > n, u (t m) ∈ B := by
    by_contra hn
    apply hInf
    apply ((finite_le_nat n).image (u ∘ t)).subset
    intro x hx
    obtain ⟨_,⟨m,rfl⟩,rfl⟩ := hB hx
    exact ⟨m,le_of_not_gt (fun h => hn ⟨m,h,hx⟩),rfl⟩
  obtain ⟨k,hk,hmem⟩ := Nat.exists_strictMono_subsequence hunb
  refine ⟨t ∘ k,zeroOneComb_subsequence ht hk,range_comp_subset_range k t,?_⟩
  apply (polar I).subset_mem _ hP
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  exact hmem n

/-- A homogeneous subtree has a single ideal side on all its combs.
No homogeneity principle is used to assert that such a subtree exists. -/
theorem homogeneous_comb_side {I : PrintedIdeal N} (hF : IsFrechet I)
    {u : BinNode → N} (hu : IsGapInjection I u)
    {φ : BinNode → BinNode} (hh : HomogeneousSubtree I u φ) :
    ∃ j, ∀ t, IsZeroOneComb t → range t ⊆ range φ → u '' range t ∈ (gapSide I j).carrier := by
  obtain ⟨c,hc⟩ := hh.2.2
  cases c with
  | some j => exact ⟨j,fun _ ht hs => (combColor_some_iff hu ht j).1 (hc _ ht hs)⟩
  | none =>
    refine ⟨false,?_⟩
    intro t ht hs
    change u '' range t ∈ I.carrier
    by_contra hn
    obtain ⟨v,hv,hvt,hvp⟩ := thin_comb_to_polar hF ht hn
    have hc' := (combColor_some_iff hu hv true).2 hvp
    rw [hc _ hv (hvt.trans hs)] at hc'
    contradiction

#print axioms measurable_combColor_on_sets
#print axioms measurable_combColor
#print axioms zeroOneComb_subsequence
#print axioms combColor_some_iff
#print axioms thin_comb_to_polar
#print axioms homogeneous_comb_side

end InvariantsUniversality.Return.CountableSeparation
