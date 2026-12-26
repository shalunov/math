import IUPrimeExtensionColumns
import Mathlib.Computability.Partrec
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Baire.Lemmas
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Sum

/-!
# The degree of the example, Corollary 9.2.4

This module proves the complete receiver for the fixed §9.2.2 example.
It does not construct the upstream example. The only upstream facts used
in `of_presentation` are `HasCube C`, `Presents C N` and `OriginalSelect N`.
All positive-measure and nonmeagerness tests in the mixed case are proved here.
-/

section IU924TypesPart

open InvariantsUniversality InvariantsUniversality.PrimeExtension
open Function MeasureTheory Set
namespace IU924Types

abbrev B := ℕ → ℕ
abbrev W := Cantor
def pref (x : B) (n : ℕ) := (List.range n).map x
def RecClosed (A : Set B) : Prop :=
  ∃ f : List ℕ → Bool, Computable f ∧ ∀ x, x ∈ A ↔ ∀ n, f (pref x n) = true
def Sigma (A : Set B) : Prop :=
  ∃ f : (List ℕ × List ℕ) → Bool, Computable f ∧
    ∀ x, x ∈ A ↔ ∃ y : B, ∀ n, f (pref x n, pref y n) = true
def Delta (A : Set B) : Prop := Sigma A ∧ Sigma Aᶜ
def pair (x : B) : B × B := (fun i => x (2*i), fun i => x (2*i+1))
def bits (x : B) : W := fun i => x i % 2 == 1
def proj (x : B) : W := bits (pair x).1
def DP (P : B → Set B) := Delta {x | (pair x).2 ∈ P (pair x).1}
def DB (R : B → B → Prop) := Delta {x | R (pair x).1 (pair x).2}
def DW (R : W → W → Prop) := Delta {x | R (bits (pair x).1) (bits (pair x).2)}
def F (x y : W) : Prop :=
  {i : ℕ | {j : ℕ | x (Nat.pair i j) ≠ y (Nat.pair i j)}.Infinite}.Finite
def Pull (N : Set B) (R : W → W → Prop) (x y : B) : Prop :=
  x = y ∨ (x ∈ N ∧ y ∈ N ∧ R (proj x) (proj y))
def Presents (C : Set W) (N : Set B) : Prop :=
  RecClosed N ∧ IsClosed N ∧ (∀ x ∈ N, ∀ i, x (2*i) < 2) ∧ proj '' N = C
abbrev Law := ProbabilityMeasure B
def Uniform (μ : ℕ → Law) : Prop :=
  Delta {x | ∃ (n : ℕ) (u : List ℕ) (a b : ℕ),
    x 0 = Encodable.encode (n,u,a,b) ∧
    (a : ENNReal) / (↑b + 1) < (μ n : Measure B) {y | pref y u.length = u}}
def K (A : Set B) := A.Nonempty ∧ IsSigmaCompact A
def Qual (P : B → Set B) : Prop :=
  (∃ μ : Law, Uniform (fun _ => μ) ∧ ∀ x, 0 < (μ : Measure B) (P x)) ∨
  (∀ x, ¬ IsMeagre (P x)) ∨ (∀ x, K (P x)) ∨
  (∃ μ : ℕ → Law, Uniform μ ∧
     ∀ x, (∃ n, 0 < (μ n : Measure B) (P x)) ∨ ¬ IsMeagre (P x) ∨ K (P x))
def Select (N : Set B) (E : B → B → Prop) : Prop :=
  ∀ P : B → Set B, DP P → (∀ x y, E x y → P x = P y) → Qual P →
    ∃ s : B → B, DB (fun x y => s x = y) ∧ (∀ x, s x ∈ P x) ∧
      (∀ x y, E x y → s x = s y) ∧ ∀ x ∈ N, ∀ y ∈ N, s x = s y
def Both (N : Set B) (e : W → N) (R : W → W → Prop) : Prop :=
  (∀ x y : N, Pull N R x y ↔ R (proj x) (proj y)) ∧
  (∀ x y : W, R x y ↔ Pull N R (e x) (e y))
def Result (N : Set B) : Prop :=
  Equivalence (Pull N F) ∧ DB (Pull N F) ∧ Select N (Pull N F) ∧
  (¬ ∃ g : N → B, Measurable g ∧ ∀ x y : N, Pull N F x y ↔ g x = g y) ∧
  Measurable (fun x : N => proj x) ∧
  (∃ e : W → N, Continuous e ∧ Injective e ∧ Measurable e ∧
    (∀ x y, changedColumns (proj (e x)) (proj (e y)) = changedColumns x y) ∧
    Both N e F ∧ ∀ I J : BitIdeal ℕ, Both N e (primeCompose I J).Rel) ∧
  ∀ R : W → W → Prop, Equivalence R → MeasurableSet {p : W × W | R p.1 p.2} →
    (∀ x y, F x y → R x y) →
    Equivalence (Pull N R) ∧ MeasurableSet {p : B × B | Pull N R p.1 p.2} ∧
    (DW R → DB (Pull N R)) ∧ Select N (Pull N R)

def OneTest (P : B → Set B) : Prop :=
  (∃ μ : Law, Uniform (fun _ => μ) ∧ ∀ x, 0 < (μ : Measure B) (P x)) ∨
  (∀ x, ¬ IsMeagre (P x)) ∨ (∀ x, K (P x))
def OriginalSelect (N : Set B) : Prop :=
  ∀ P : B → Set B, DP P → (∀ x y, Pull N F x y → P x = P y) → OneTest P →
    ∃ s : B → B, DB (fun x y => s x = y) ∧ (∀ x, s x ∈ P x) ∧
      (∀ x y, Pull N F x y → s x = s y) ∧ ∀ x ∈ N, ∀ y ∈ N, s x = s y
def HasCube (C : Set W) : Prop :=
  ∃ a S, JPCube.LocalFree jpColumn S ∧ JPCube.cube a S ⊆ C
structure Example922 (C : Set W) (N : Set B) : Prop where
  saturated : ∀ x ∈ C, ∀ y, F x y → y ∈ C
  analytic : Sigma {x | bits x ∈ C}
  cube : HasCube C
  closed : Presents C N
  uniform : OriginalSelect N

end IU924Types

end IU924TypesPart

section IU924RowsPart

open InvariantsUniversality InvariantsUniversality.PrimeExtension
open Set Function Filter
namespace IU924Types

def rowDiff (x y : W) (n : ℕ) : Set ℕ :=
  {j | x (Nat.pair n j) ≠ y (Nat.pair n j)}

theorem f_equiv : Equivalence F := by
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h k => ?_⟩
  · simp [F, Set.Infinite]
  · simpa only [F, ne_comm] using h
  · change {n | (rowDiff x y n).Infinite}.Finite at h
    change {n | (rowDiff y z n).Infinite}.Finite at k
    apply (h.union k).subset
    intro i hi
    by_contra hn
    rw [mem_union, not_or] at hn
    apply hi
    apply ((not_infinite.mp hn.1).union (not_infinite.mp hn.2)).subset
    intro j hj
    by_contra hh
    simp only [mem_union, rowDiff, mem_ofPred_eq, not_or, not_not] at hh
    exact hj (hh.1.trans hh.2)

theorem same_row {e : ℕ → ℕ} (hc : ∀ i, jpColumn (e i) = jpColumn i) (n j : ℕ) :
    Nat.pair n (e (Nat.pair n j)).unpair.2 = e (Nat.pair n j) := by
  have h : (e (Nat.pair n j)).unpair.1 = n := by
    simpa [jpColumn] using congrArg Prod.fst (hc (Nat.pair n j))
  exact (congrArg (fun m => Nat.pair m (e (Nat.pair n j)).unpair.2) h.symm).trans
    (Nat.pair_unpair _)

theorem row_image (a x y : W) {e : ℕ → ℕ} (he : Injective e)
    (hc : ∀ i, jpColumn (e i) = jpColumn i) (n : ℕ) :
    rowDiff (columnFill a e x) (columnFill a e y) n =
      (fun j => (e (Nat.pair n j)).unpair.2) '' rowDiff x y n := by
  ext j
  constructor
  · intro h
    change columnFill a e x (Nat.pair n j) ≠ columnFill a e y (Nat.pair n j) at h
    by_cases hr : Nat.pair n j ∈ range e
    · obtain ⟨i,hi⟩ := hr
      have hr' : i.unpair.1 = n := by
        simpa [jpColumn,hi] using (congrArg Prod.fst (hc i)).symm
      have heq : Nat.pair n i.unpair.2 = i := by rw [← hr', Nat.pair_unpair]
      refine ⟨i.unpair.2,?_,by simp [heq,hi]⟩
      simpa only [rowDiff,mem_ofPred_eq,heq,← hi,columnFill_read he] using h
    · exact False.elim (h (by simp [columnFill,hr]))
  · rintro ⟨k,hk,rfl⟩
    simpa only [rowDiff,mem_ofPred_eq,same_row hc,columnFill_read he] using hk

theorem f_filling (a x y : W) {e : ℕ → ℕ} (he : Injective e)
    (hc : ∀ i, jpColumn (e i) = jpColumn i) :
    F (columnFill a e x) (columnFill a e y) ↔ F x y := by
  have h (i : ℕ) : Injective fun j => (e (Nat.pair i j)).unpair.2 := by
    intro j k hj
    have heq : e (Nat.pair i j) = e (Nat.pair i k) :=
      (same_row hc i j).symm.trans ((congrArg (Nat.pair i) hj).trans (same_row hc i k))
    simpa using congrArg (fun u => Nat.unpair u |>.2) (he heq)
  change {n | (rowDiff (columnFill a e x) (columnFill a e y) n).Infinite}.Finite ↔
    {n | (rowDiff x y n).Infinite}.Finite
  suffices {n | (rowDiff (columnFill a e x) (columnFill a e y) n).Infinite} =
      {n | (rowDiff x y n).Infinite} by rw [this]
  ext n
  simp only [mem_ofPred_eq,row_image a x y he hc, infinite_image_iff (h n).injOn]

theorem cube_map {A : Set W} (hA : HasCube A) :
    ∃ f : W → W, Continuous f ∧ Injective f ∧ range f ⊆ A ∧
      (∀ x y, changedColumns (f x) (f y) = changedColumns x y) ∧
      ∀ x y, F (f x) (f y) ↔ F x y := by
  obtain ⟨a,S,h,hc⟩ := hA
  obtain ⟨e,he,hs,hcol⟩ := prime_free_columns_inject h
  exact ⟨_,columnFill_continuous a e,columnFill_injective a he,
    (columnFill_into_cube hs a).trans hc,columnFill_preserves_columns he hcol a,
    fun x y => f_filling a x y he hcol⟩

theorem proj_continuous : Continuous proj := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := fun n : ℕ => n % 2 == 1)).comp
    (continuous_apply (2*i))

theorem pull_equivalence {R : W → W → Prop} (h : Equivalence R) (N : Set B) :
    Equivalence (Pull N R) := by
  refine ⟨fun _ => Or.inl rfl,?_,?_⟩
  · rintro x y (rfl|⟨hx,hy,hr⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy,hx,h.symm hr⟩
  · rintro x y z (rfl|⟨hx,hy,hr⟩) hz
    · exact hz
    rcases hz with rfl|⟨_,hz,hz'⟩
    · exact Or.inr ⟨hx,hy,hr⟩
    · exact Or.inr ⟨hx,hz,h.trans hr hz'⟩

theorem pull_on {N : Set B} {R : W → W → Prop} (h : ∀ x, R x x) (x y : N) :
    Pull N R x y ↔ R (proj x) (proj y) := by
  constructor
  · rintro (he|hr)
    · rw [he]
      exact h _
    · exact hr.2.2
  · exact fun hr => .inr ⟨x.property,y.property,hr⟩

theorem pull_borel {N : Set B} (hN : IsClosed N) {R : W → W → Prop}
    (hR : MeasurableSet {p : W × W | R p.1 p.2}) :
    MeasurableSet {p : B × B | Pull N R p.1 p.2} := by
  have he : IsClosed {p : B × B | p.1 = p.2} := isClosed_eq continuous_fst continuous_snd
  exact he.measurableSet.union ((hN.measurableSet.preimage measurable_fst).inter
    ((hN.measurableSet.preimage measurable_snd).inter
      (hR.preimage ((proj_continuous.measurable.comp measurable_fst).prodMk
        (proj_continuous.measurable.comp measurable_snd)))))

end IU924Types

end IU924RowsPart

section IU924NonSmoothPart

open InvariantsUniversality InvariantsUniversality.PrimeExtension
open Set Function Filter

namespace IU924Types

def invert (x : W) : W := fun i => !x i

theorem invert_cont : Continuous invert := by
  exact continuous_pi fun i =>
    (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)

def invertHomeo : W ≃ₜ W where
  toEquiv := ⟨invert,invert,fun x => by ext i; simp [invert],
    fun x => by ext i; simp [invert]⟩
  continuous_toFun := invert_cont
  continuous_invFun := invert_cont

theorem f_neg (x : W) : ¬ F x (invert x) := by
  have diff (i : ℕ) : rowDiff x (invert x) i = univ := by
    ext j
    simp only [rowDiff,mem_ofPred_eq,invert,mem_univ,iff_true]
    cases x (Nat.pair i j) <;> decide
  change ¬ {i | (rowDiff x (invert x) i).Infinite}.Finite
  simp only [diff, infinite_univ,ofPred_true]
  exact infinite_univ

theorem f_flip (x : W) (s : Finset ℕ) : F x (JPCube.flip s x) := by
  have h (i : ℕ) : (rowDiff x (JPCube.flip s x) i).Finite := by
    have hi : Injective (Nat.pair i) := by
      intro j k hj
      simpa using congrArg (fun u => (Nat.unpair u).2) hj
    apply (s.finite_toSet.preimage hi.injOn).subset
    intro j hj
    by_contra hh
    apply hj
    exact (ite_eq_right (show Nat.pair i j ∉ s from hh)).symm
  change {i | (rowDiff x (JPCube.flip s x) i).Infinite}.Finite
  simp [Set.Infinite, h]

/-- A finite flip reaches every prefix of the complement. For a countable family of
Borel tests, the same input and its complement avoid every approximation error. -/
theorem f_no_classifier :
    ¬ ∃ g : W → B, Measurable g ∧ ∀ x y, F x y ↔ g x = g y := by
  rintro ⟨g,mg,hg⟩
  have ha (i k : ℕ) : ∃ U : Set W, IsOpen U ∧
      ∀ᶠ x in residual W, g x i = k ↔ x ∈ U := by
    have hm : MeasurableSet {x | g x i = k} :=
      (measurableSet_singleton k).preimage ((measurable_pi_apply i).comp mg)
    obtain ⟨U,hU,he⟩ := hm.residualEq_isOpen
    exact ⟨U,hU,eventuallyEqSet_iff.mp he⟩
  choose U hu he using ha
  have hall : ∀ᶠ x in residual W, ∀ i k, g x i = k ↔ x ∈ U i k :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr (he i)
  have hn : ∀ᶠ x in residual W, ∀ i k, g (invert x) i = k ↔ invert x ∈ U i k :=
    (tendsto_residual_of_isOpenMap invert_cont invertHomeo.isOpenMap).eventually hall
  have hf : ∀ᶠ x in residual W, ∀ s : Finset ℕ, ∀ i k,
      g (JPCube.flip s x) i = k ↔ JPCube.flip s x ∈ U i k :=
    eventually_countable_forall.mpr fun s =>
      (tendsto_residual_of_isOpenMap (JPCube.continuous_flip s)
        (JPCube.flipHomeomorph s).isOpenMap).eventually hall
  obtain ⟨x,hx,hfx⟩ := (dense_of_mem_residual (hn.and hf)).nonempty
  apply f_neg x
  apply (hg _ _).mpr
  funext i
  obtain ⟨n,_,hs⟩ := JPCube.exists_prefix (hu i _) ((hx i _).mp rfl) 0
  have hi : JPCube.flip (Finset.range n) x ∈ PiNat.cylinder (invert x) n := by
    apply PiNat.mem_cylinder_iff.mpr
    intro j hj
    simp [JPCube.flip,invert,hj]
  exact (congrFun ((hg _ _).mp (f_flip x (Finset.range n))) i).trans
    ((hfx _ i _).mpr (hs hi))

end IU924Types

end IU924NonSmoothPart

section IU924SectionPart

/-!
A closed relation with total projection onto Cantor space admits a section
with the Baire property, continuous on a dense Gδ. For each output prefix
we keep the points at which its projection is nonmeagre in every neighborhood.
No regularity of the individual projections is required.
-/

noncomputable section
namespace IU924Types
open Set Filter Topology TopologicalSpace
open scoped Classical

namespace SectionTree

section Support
variable {X : Type*} [TopologicalSpace X]

/-- The points at which a set is locally of second category. -/
def support (A : Set X) : Set X :=
  {x | ∀ U : Set X, IsOpen U → x ∈ U → ¬ IsMeagre (U ∩ A)}

theorem closed_support (A : Set X) : IsClosed (support A) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  change ¬ ∀ U : Set X, IsOpen U → x ∈ U → ¬ IsMeagre (U ∩ A) at hx
  push Not at hx
  obtain ⟨U,ho,hu,hm⟩ := hx
  exact ⟨U, fun _ hy h => h U ho hy hm, ho, hu⟩

theorem exceptional [SecondCountableTopology X] (A : Set X) : IsMeagre (A \ interior (support A)) := by
  let S := {U ∈ countableBasis X | IsMeagre (U ∩ A)}
  have hS : S.Countable := (countable_countableBasis X).mono (sep_subset _ _)
  have hu : IsMeagre (⋃ U ∈ S, U ∩ A) := isMeagre_biUnion hS (fun _ h => h.2)
  have hf : IsMeagre (frontier (support A)) :=
    (isClosed_frontier.isNowhereDense_iff.mpr (interior_frontier (closed_support A))).isMeagre
  refine (hu.union hf).mono ?_
  rintro x ⟨hx,hout⟩
  by_cases hs : x ∈ support A
  · right
    rw [(closed_support A).frontier_eq]
    exact ⟨hs,hout⟩
  left
  change ¬ ∀ U : Set X, IsOpen U → x ∈ U → ¬ IsMeagre (U ∩ A) at hs
  push Not at hs
  obtain ⟨U,ho,hU,hm⟩ := hs
  obtain ⟨V,hV,hxV,hsub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hU ho
  exact mem_biUnion ⟨hV,hm.mono (inter_subset_inter hsub (Subset.refl _))⟩ ⟨hxV,hx⟩

end Support

variable (T : Set (W × B))

/-- Projection after prescribing an output prefix. -/
def projection (u : List ℕ) : Set W :=
  {x | ∃ y : B, (x,y) ∈ T ∧ pref y u.length = u}

def live (u : List ℕ) : Set W := support (projection T u)

theorem live_closed (u : List ℕ) : IsClosed (live T u) := closed_support _

private theorem extend_projection {u : List ℕ} {x : W} (h : x ∈ projection T u) :
    ∃ i : ℕ, x ∈ projection T (u ++ [i]) := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨y u.length,y,hy,?_⟩
  simp only [List.length_append, List.length_singleton, pref, List.range_succ,
    List.map_append, List.map_singleton]
  exact congrArg (· ++ [y u.length]) he

/-- Each prefix can be rejected on an open set or accepted and extended
on open sets. We impose this simultaneously for every prefix. -/
def test (u : List ℕ) : Set W :=
  (live T u)ᶜ ∪ (interior (live T u) ∩ ⋃ i : ℕ, interior (live T (u ++ [i])))

private theorem test_open (u : List ℕ) : IsOpen (test T u) :=
  (live_closed T u).isOpen_compl.union (isOpen_interior.inter (isOpen_iUnion fun _ => isOpen_interior))

private theorem test_dense (u : List ℕ) : Dense (test T u) := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨x,hx⟩
  by_cases hl : x ∈ live T u
  · have hm := hl U ho hx
    have hbad := (exceptional (projection T u)).union
      (isMeagre_iUnion fun i : ℕ => exceptional (projection T (u ++ [i])))
    by_contra hn
    apply hm
    apply hbad.mono
    rintro z ⟨hz,hzu⟩
    by_cases hzl : z ∈ interior (live T u)
    · right
      obtain ⟨i,hi⟩ := extend_projection T hzu
      exact mem_iUnion.mpr ⟨i,hi,fun hit => hn ⟨z,hz,Or.inr ⟨hzl,mem_iUnion.mpr ⟨i,hit⟩⟩⟩⟩
    · exact Or.inl ⟨hzu,hzl⟩
  · exact ⟨x,hx,Or.inl hl⟩

def core : Set W := ⋂ u : List ℕ, test T u

theorem core_gdelta : IsGδ (core T) := IsGδ.iInter_of_isOpen (test_open T)

theorem core_dense : Dense (core T) := dense_iInter_of_isOpen (test_open T) (test_dense T)

private theorem verdict {x : W} (hx : x ∈ core T) {u : List ℕ} (hl : x ∈ live T u) :
    x ∈ interior (live T u) ∧ ∃ i : ℕ, x ∈ live T (u ++ [i]) := by
  obtain ⟨hi,h⟩ := (mem_iInter.mp hx u).resolve_left (fun hn => hn hl)
  obtain ⟨i,hi'⟩ := mem_iUnion.mp h
  exact ⟨hi,i,interior_subset hi'⟩

def digit (x : W) (u : List ℕ) : ℕ :=
  if h : ∃ i : ℕ, x ∈ live T (u ++ [i]) then Nat.find h else 0

private theorem chosen {x : W} (hx : x ∈ core T) {u : List ℕ} (hl : x ∈ live T u) :
    x ∈ live T (u ++ [digit T x u]) ∧ ∀ i < digit T x u, x ∉ live T (u ++ [i]) := by
  have h := (verdict T hx hl).2
  rw [digit, dite_eq_left h]
  exact (Nat.find_eq_iff h).mp rfl

private theorem digit_local {x : W} (hx : x ∈ core T) {u : List ℕ} (hl : x ∈ live T u) :
    ∀ᶠ z in 𝓝 x, digit T z u = digit T x u := by
  obtain ⟨hi,hj⟩ := chosen T hx hl
  have hac := mem_interior_iff_mem_nhds.mp (verdict T hx hi).1
  have hre : ∀ᶠ z in 𝓝 x, ∀ i ∈ Iio (digit T x u), z ∉ live T (u ++ [i]) :=
    (eventually_all_finite (finite_Iio _)).mpr fun i h =>
      (live_closed T _).isOpen_compl.mem_nhds (hj i h)
  filter_upwards [hac,hre] with z hz hz'
  have h : ∃ i : ℕ, z ∈ live T (u ++ [i]) := ⟨_,hz⟩
  rw [digit, dite_eq_left h]
  exact (Nat.find_eq_iff h).mpr ⟨hz,hz'⟩

def node (x : W) : ℕ → List ℕ
  | 0 => []
  | n + 1 => node x n ++ [digit T x (node x n)]

def branch (x : W) : B := fun n => digit T x (node T x n)

theorem prefix_branch (x : W) (n : ℕ) : pref (branch T x) n = node T x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pref, List.range_succ, List.map_append, List.map_singleton, node]
    exact congrArg (· ++ [branch T x n]) ih

variable (ht : ∀ x : W, ∃ y, (x,y) ∈ T)
include ht

theorem node_live {x : W} (hx : x ∈ core T) (n : ℕ) : x ∈ live T (node T x n) := by
  induction n with
  | zero =>
    intro U ho hU hm
    apply not_isMeagre_of_isOpen ho ⟨x,hU⟩
    refine hm.mono ?_
    intro z hz
    obtain ⟨y,hy⟩ := ht z
    exact ⟨hz,y,hy,rfl⟩
  | succ n ih => exact (chosen T hx ih).1

private theorem node_local {x : W} (hx : x ∈ core T) (n : ℕ) :
    ∀ᶠ z in 𝓝 x, node T z n = node T x n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [ih,digit_local T hx (node_live T ht hx n)] with z hz hd
    rw [node, node, hz, hd]

theorem branch_continuous {x : W} (hx : x ∈ core T) : ContinuousAt (branch T) x := by
  apply continuousAt_pi.mpr
  intro n
  refine (tendsto_const_nhds (x := branch T x n)).congr' ?_
  filter_upwards [node_local T ht hx n,digit_local T hx (node_live T ht hx n)] with z hz hd
  simp only [branch,hz,hd]

theorem branch_mem (hc : IsClosed T) {x : W} (hx : x ∈ core T) : (x,branch T x) ∈ T := by
  apply hc.closure_subset
  rw [mem_closure_iff]
  intro G ho hxG
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hxG)
  obtain ⟨U',hU',ho',hx'⟩ := mem_nhds_iff.mp hU
  obtain ⟨V',hV',hv',hb'⟩ := mem_nhds_iff.mp hV
  obtain ⟨_,⟨y,n,rfl⟩,hby,hy⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hb' hv'
  have hl := node_live T ht hx n
  rw [← prefix_branch] at hl
  obtain ⟨z,hz,t,hzt,he⟩ := nonempty_of_not_isMeagre (hl U' ho' hx')
  have hp : pref t n = pref (branch T x) n := by simpa [pref] using he
  refine ⟨(z,t),hUV ⟨hU' hz,hV' (hy ?_)⟩,hzt⟩
  apply PiNat.mem_cylinder_iff.mpr
  intro i hi
  exact (List.map_inj_left.mp hp i (List.mem_range.mpr hi)).trans (PiNat.mem_cylinder_iff.mp hby i hi)

end SectionTree

open SectionTree

/-- A total section with the Baire property and a dense Gδ continuity core.
The values off the core may be chosen arbitrarily in the corresponding fibers. -/
theorem baire_section (T : Set (W × B)) (hc : IsClosed T) (ht : ∀ x : W, ∃ y, (x,y) ∈ T) :
    ∃ (s : W → B) (D : Set W), IsGδ D ∧ Dense D ∧ ContinuousOn s D ∧
      (∀ x : W, (x,s x) ∈ T) ∧ ∀ A : Set B, MeasurableSet A → BaireMeasurableSet (s ⁻¹' A) := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice ht
  let s (x : W) : B := if x ∈ core T then branch T x else f x
  have hs : ContinuousOn s (core T) := by
    have hb : ContinuousOn (branch T) (core T) :=
      fun _ hx => (branch_continuous T ht hx).continuousWithinAt
    exact hb.congr fun x hx => ite_eq_left hx
  refine ⟨s,core T,core_gdelta T,core_dense T,hs,?_,?_⟩
  · intro x
    by_cases hx : x ∈ core T
    · simpa only [s,ite_eq_left hx] using branch_mem T ht hc hx
    · simpa only [s,ite_eq_right hx] using hf x
  · intro A hA
    have hm : MeasurableSet ((s ⁻¹' A) ∩ core T) := by
      have hu : MeasurableSet ((Subtype.val : core T → W) ⁻¹' (s ⁻¹' A)) :=
        hA.preimage (continuousOn_iff_continuous_domRestrict.mp hs).measurable
      have hv := (MeasurableEmbedding.subtype_coe (core_gdelta T).measurableSet).measurableSet_image.mpr hu
      rwa [image_preimage_eq_inter_range, Subtype.range_coe] at hv
    apply hm.baireMeasurableSet.congr
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [residual_of_dense_Gδ (core_gdelta T) (core_dense T)] with x hx
    exact ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩

/-- The form needed for the pullback embedding. -/
theorem section_core (T : Set (W × B)) (hc : IsClosed T) (ht : ∀ x : W, ∃ y, (x,y) ∈ T) :
    ∃ (s : W → B) (D : Set W), MeasurableSet D ∧ ¬ IsMeagre D ∧ ContinuousOn s D ∧
      ∀ x ∈ D, (x,s x) ∈ T := by
  obtain ⟨s,D,hg,hd,hs,hm,_⟩ := baire_section T hc ht
  exact ⟨s,D,hg.measurableSet,not_isMeagre_of_isGδ_of_dense hg hd,hs,fun x _ => hm x⟩

end IU924Types
end

#print axioms IU924Types.baire_section
#print axioms IU924Types.section_core

end IU924SectionPart

section IU924DegreePart

open InvariantsUniversality InvariantsUniversality.PrimeExtension
open Function Set
namespace IU924Types

/-- No effective selector, saturation, or choice of the upstream codes is needed for
the two degree comparisons. The particular presentation and projection are fixed. -/
theorem degree_copy {C : Set W} {N : Set B} (hc : HasCube C) (hp : Presents C N) :
    ∃ e : W → N, Continuous e ∧ Injective e ∧ Measurable e ∧
      (∀ x y, changedColumns (proj (e x)) (proj (e y)) = changedColumns x y) ∧
      Both N e F ∧ ∀ I J : BitIdeal ℕ, Both N e (primeCompose I J).Rel := by
  obtain ⟨u,hu,iu,ru,cu,fu⟩ := cube_map hc
  let T : Set (W × B) := {p | p.2 ∈ N ∧ proj p.2 = u p.1}
  have hT : IsClosed T := (hp.2.1.preimage continuous_snd).inter
    (isClosed_eq (proj_continuous.comp continuous_snd) (hu.comp continuous_fst))
  have tT : ∀ x : W, ∃ y, (x,y) ∈ T := by
    intro x
    have hx : u x ∈ C := ru (mem_range_self x)
    rw [← hp.2.2.2] at hx
    exact hx
  obtain ⟨s,D,md,nd,hs,ts⟩ := section_core T hT tT
  obtain ⟨v,hv,iv,rv,cv,fv⟩ :=
    cube_map (A := D) (JPCube.exists_cube_of_nonmeagre jp_column_infinite md nd)
  have hdx (x) : v x ∈ D := rv (mem_range_self x)
  let e : W → N := fun x => ⟨s (v x),(ts (v x) (hdx x)).1⟩
  have he : Continuous e :=
    (hs.comp_continuous hv hdx).subtype_mk (fun x => (ts (v x) (hdx x)).1)
  have pe (x) : proj (e x) = u (v x) := (ts (v x) (hdx x)).2
  have ce (x y) : changedColumns (proj (e x)) (proj (e y)) = changedColumns x y := by
    rw [pe,pe,cu,cv]
  refine ⟨e,he,?_,he.measurable,ce,⟨pull_on f_equiv.refl,?_⟩,?_⟩
  · intro x y h
    apply iv
    apply iu
    rw [← pe,← pe,h]
  · intro x y
    rw [pull_on f_equiv.refl,pe,pe,fu,fv]
  · intro I J
    refine ⟨pull_on (primeCompose I J).rel_refl,fun x y => ?_⟩
    rw [pull_on (primeCompose I J).rel_refl]
    exact (primeCompose_columns_determine I J (ce x y)).symm

theorem nonsmooth_of_copy {N : Set B} {e : W → N} (me : Measurable e)
    (h : Both N e F) :
    ¬ ∃ g : N → B, Measurable g ∧ ∀ x y : N, Pull N F x y ↔ g x = g y := by
  rintro ⟨g,mg,hg⟩
  exact f_no_classifier ⟨g ∘ e,mg.comp me,fun x y => (h.2 x y).trans (hg _ _)⟩

end IU924Types

end IU924DegreePart

section IU924EffectiveCorePart

/-!
Uniform effective relations on Baire space, with one discrete parameter.
The witnesses in all constructions are Baire-space sequences. All finite tests
are ordinary total computable Boolean functions in Mathlib's sense.
-/

namespace IU924Types
open Set
variable {α β : Type} [Primcodable α] [Primcodable β]

def ES (P : α → B → Prop) : Prop :=
  ∃ f : α × List ℕ × List ℕ → Bool, Computable f ∧
    ∀ a x, P a x ↔ ∃ y : B, ∀ n, f (a, pref x n, pref y n) = true

def ED (P : α → B → Prop) : Prop := ES P ∧ ES (fun a x => ¬ P a x)

theorem pref_len (x : B) (n : ℕ) : (pref x n).length = n := by simp [pref]

theorem pref_take (x : B) {n m : ℕ} (h : m ≤ n) : (pref x n).take m = pref x m := by
  rw [pref, ← List.map_take, List.take_range, min_eq_left h]; rfl

theorem get_pref (x : B) {n i : ℕ} (h : i < n) : (pref x n).getD i 0 = x i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rwa [pref_len])]
  simp [pref]

theorem pref_succ (x : B) (n : ℕ) :
    pref x (n+1) = x 0 :: pref (fun i => x (i+1)) n := by
  simp only [pref, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

theorem ES.of_iff {P Q : α → B → Prop} (h : ES P)
    (e : ∀ a x, P a x ↔ Q a x) : ES Q := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun a x => (e a x).symm.trans (he a x)⟩

theorem ED.of_iff {P Q : α → B → Prop} (h : ED P)
    (e : ∀ a x, P a x ↔ Q a x) : ED Q :=
  ⟨h.1.of_iff e,h.2.of_iff fun a x => not_congr (e a x)⟩

theorem ED.neg {P : α → B → Prop} (h : ED P) : ED (fun a x => ¬ P a x) :=
  ⟨h.2,h.1.of_iff fun _ _ => not_not.symm⟩

theorem ES.pull {P : α → B → Prop} (h : ES P) {g : β → α} (hg : Computable g) :
    ES (fun b x => P (g b) x) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨fun p => f (g p.1, p.2), hf.comp ((hg.comp .fst).pair .snd),fun b => he (g b)⟩

theorem ED.pull {P : α → B → Prop} (h : ED P) {f : β → α} (hf : Computable f) :
    ED (fun b x => P (f b) x) := ⟨h.1.pull hf,h.2.pull hf⟩

theorem ES.existsNat {P : α × ℕ → B → Prop} (h : ES P) :
    ES (fun a x => ∃ i : ℕ, P (a,i) x) := by
  obtain ⟨f,hf,he⟩ := h
  let g (p : α × List ℕ × List ℕ) :=
    bif p.2.2.length == 0 then true else
      f ((p.1, p.2.2.getD 0 0), p.2.1.take p.2.2.length.pred, p.2.2.tail)
  have hg : Computable g := by
    have hy : Computable (fun p : α × List ℕ × List ℕ => p.2.2) :=
      Computable.snd.comp .snd
    have hl := Computable.list_length.comp hy
    exact Computable.cond (Primrec.beq.to_comp.comp hl (.const 0)) (.const true)
      (hf.comp ((Computable.fst.pair ((Primrec.list_getD 0).to_comp.comp hy (.const 0))).pair
        ((Primrec.list_take.to_comp.comp (Computable.pred.comp hl)
          (Computable.fst.comp .snd)).pair (Primrec.list_tail.to_comp.comp hy))))
  have step (a : α) (x y : B) (n : ℕ) :
      g (a,pref x (n+1),pref y (n+1)) =
        f ((a,y 0),pref x n,pref (fun i => y (i+1)) n) := by
    simp only [g, pref_len, Nat.pred_succ, get_pref y (Nat.succ_pos n),
      pref_take x (Nat.le_succ n)]
    rw [pref_succ y]; rfl
  refine ⟨g,hg,fun a x => ?_⟩
  simp only [he]
  constructor
  · rintro ⟨i,y,hy⟩
    refine ⟨fun n => Nat.casesOn n i y, ?_⟩
    rintro (_|n)
    · rfl
    · rw [step]; exact hy n
  · rintro ⟨y,hy⟩
    exact ⟨y 0,fun i => y (i+1),fun n => (step a x y n).symm.trans (hy (n+1))⟩

private def rowPref (i m : ℕ) (l : List ℕ) :=
  (List.range m).map fun j => l.getD (Nat.pair i j) 0

private theorem rowPref_comp {i m : α → ℕ} {l : α → List ℕ}
    (hi : Primrec i) (hm : Primrec m) (hl : Primrec l) :
    Primrec (fun a => rowPref (i a) (m a) (l a)) :=
  Primrec.list_map (Primrec.list_range.comp hm)
    (((Primrec.list_getD 0).comp (hl.comp .fst)
      (Primrec₂.natPair.comp (hi.comp .fst) .snd)).to₂)

private theorem rowPref_spec (i m : ℕ) (y : B) :
    rowPref i m (pref y (Nat.pair i m)) = pref (fun j => y (Nat.pair i j)) m :=
  List.map_congr_left fun _ hj => get_pref y (Nat.pair_lt_pair_right i (List.mem_range.mp hj))

/-- At stage pair(i,m) check the m-th condition on row i of the witness. -/
theorem ES.forallNat {P : α × ℕ → B → Prop} (h : ES P) :
    ES (fun a x => ∀ i : ℕ, P (a,i) x) := by
  obtain ⟨f,hf,he⟩ := h
  let g (p : α × List ℕ × List ℕ) :=
    let z := Nat.unpair p.2.2.length
    f ((p.1,z.1),p.2.1.take z.2,rowPref z.1 z.2 p.2.2)
  have hg : Computable g := by
    have hy : Primrec (fun p : α × List ℕ × List ℕ => p.2.2) := Primrec.snd.comp .snd
    have hz := Primrec.unpair.comp (Primrec.list_length.comp hy)
    have hi := Primrec.fst.comp hz
    have hm := Primrec.snd.comp hz
    exact hf.comp ((Primrec.fst.pair hi).pair ((Primrec.list_take.comp hm
      (Primrec.fst.comp .snd)).pair (rowPref_comp hi hm hy))).to_comp
  have step (a : α) (x y : B) (i m : ℕ) :
      g (a,pref x (Nat.pair i m),pref y (Nat.pair i m)) =
        f ((a,i),pref x m,pref (fun j => y (Nat.pair i j)) m) := by
    simp only [g,pref_len,Nat.unpair_pair,pref_take x (Nat.right_le_pair i m),rowPref_spec]
  refine ⟨g,hg,fun a x => ?_⟩
  simp only [he]
  constructor
  · intro hall
    choose y hy using hall
    refine ⟨fun k => y k.unpair.1 k.unpair.2, fun n => ?_⟩
    rw [← Nat.pair_unpair n,step]
    simp only [Nat.unpair_pair]
    exact hy _ _
  · rintro ⟨y,hy⟩ i
    exact ⟨fun j => y (Nat.pair i j),fun m =>
      (step a x y i m).symm.trans (hy (Nat.pair i m))⟩

theorem ED.ex {P : α × ℕ → B → Prop} (h : ED P) :
    ED (fun a x => ∃ i : ℕ, P (a,i) x) :=
  ⟨h.1.existsNat,h.2.forallNat.of_iff fun _ _ => not_exists.symm⟩

theorem ED.all {P : α × ℕ → B → Prop} (h : ED P) :
    ED (fun a x => ∀ i : ℕ, P (a,i) x) :=
  ⟨h.1.forallNat,h.2.existsNat.of_iff fun _ _ => not_forall.symm⟩


private theorem ES.chooseBranch {P Q : α → B → Prop} (hp : ES P) (hq : ES Q) :
    ES (fun p : α × ℕ => fun x => if p.2 = 0 then P p.1 x else Q p.1 x) := by
  obtain ⟨f,hf,he⟩ := hp
  obtain ⟨g,hg,he'⟩ := hq
  let k (p : (α × ℕ) × List ℕ × List ℕ) :=
    bif p.1.2 == 0 then f (p.1.1,p.2) else g (p.1.1,p.2)
  have hk : Computable k := by
    have ht : Computable (fun p : (α × ℕ) × List ℕ × List ℕ => (p.1.1,p.2)) :=
      (Computable.fst.comp .fst).pair .snd
    exact Computable.cond (Primrec.beq.to_comp.comp (Computable.snd.comp .fst) (.const 0))
      (hf.comp ht) (hg.comp ht)
  refine ⟨k,hk,?_⟩
  rintro ⟨a,_|n⟩ x
  · exact he a x
  · simp [k,he']

theorem ES.and {P Q : α → B → Prop} (hp : ES P) (hq : ES Q) :
    ES (fun a x => P a x ∧ Q a x) := by
  refine (hp.chooseBranch hq).forallNat.of_iff ?_
  intro a x
  constructor
  · exact fun h => ⟨h 0,by simpa using h 1⟩
  · rintro ⟨h,k⟩ (_|n)
    · exact h
    · simpa using k

theorem ES.or {P Q : α → B → Prop} (hp : ES P) (hq : ES Q) :
    ES (fun a x => P a x ∨ Q a x) := by
  refine (hp.chooseBranch hq).existsNat.of_iff ?_
  intro a x
  constructor
  · rintro ⟨_|n,h⟩
    · exact .inl h
    · exact .inr (by simpa using h)
  · rintro (h|k)
    · exact ⟨0,h⟩
    · exact ⟨1,by simpa using k⟩

theorem ED.and {P Q : α → B → Prop} (hp : ED P) (hq : ED Q) :
    ED (fun a x => P a x ∧ Q a x) :=
  ⟨hp.1.and hq.1,(hp.2.or hq.2).of_iff fun _ _ => not_and_or.symm⟩

theorem ED.or {P Q : α → B → Prop} (hp : ED P) (hq : ED Q) :
    ED (fun a x => P a x ∨ Q a x) :=
  ⟨hp.1.or hq.1,(hp.2.and hq.2).of_iff fun _ _ => not_or.symm⟩

theorem ES.of_comp {P : α → Prop} {f : α → Bool}
    (hf : Computable f) (e : ∀ a, P a ↔ f a = true) : ES (fun a (_ : B) => P a) := by
  refine ⟨fun p => f p.1,hf.comp .fst,fun a _ => ?_⟩
  exact (e a).trans ⟨fun h => ⟨fun _ => 0, fun _ => h⟩,fun ⟨_,h⟩ => h 0⟩

theorem ED.of_comp {P : α → Prop} {f : α → Bool}
    (hf : Computable f) (e : ∀ a, P a ↔ f a = true) : ED (fun a (_ : B) => P a) :=
  ⟨ES.of_comp hf e,ES.of_comp (Primrec.not.to_comp.comp hf) fun a => by simp [e a]⟩

theorem ED.of_primrec {P : α → Prop} (h : PrimrecPred P) :
    ED (fun a (_ : B) => P a) := by
  classical
  exact ED.of_comp h.decide.to_comp fun _ => (decide_eq_true_eq).symm.to_iff

theorem Sigma.toES {P : B → Prop} (h : Sigma {x | P x}) :
    ES (fun (_ : α) x => P x) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨fun p => f p.2,hf.comp .snd,fun _ => he⟩

theorem Delta.toED {P : B → Prop} (h : Delta {x | P x}) :
    ED (fun (_ : α) x => P x) :=
  ⟨h.1.toES,Sigma.toES (P := fun x => ¬ P x) h.2⟩

theorem ES.toSigma {P : α → B → Prop} (h : ES P) (a : α) :
    Sigma {x | P a x} := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨fun p => f (a,p),hf.comp ((Computable.const a).pair .id),he a⟩

theorem ED.toDelta {P : α → B → Prop} (h : ED P) (a : α) :
    Delta {x | P a x} := ⟨h.1.toSigma a,h.2.toSigma a⟩

private theorem ES.fromUnary {R : ℕ → Prop} (h : Sigma {x : B | R (x 0)}) :
    ES (fun n (_ : B) => R n) := by
  obtain ⟨f,hf,he⟩ := h
  let g (p : ℕ × List ℕ × List ℕ) :=
    f ((List.range p.2.2.length).map (fun _ => p.1),p.2.2)
  have hg : Computable g := by
    have hy : Primrec (fun p : ℕ × List ℕ × List ℕ => p.2.2) := Primrec.snd.comp .snd
    exact hf.comp (((Primrec.list_range.comp (Primrec.list_length.comp hy)).list_map
      (Primrec.fst.comp Primrec.fst).to₂).pair hy).to_comp
  refine ⟨g,hg,fun n _ => ?_⟩
  simp only [g,pref_len]
  exact he (fun _ => n)

theorem ED.fromUnary {R : ℕ → Prop} (h : Delta {x : B | R (x 0)}) :
    ED (fun n (_ : B) => R n) :=
  ⟨ES.fromUnary h.1,ES.fromUnary (R := fun n => ¬ R n) h.2⟩

private theorem ES.toUnary {R : ℕ → Prop} (h : ES (fun n (_ : B) => R n)) :
    Sigma {x : B | R (x 0)} := by
  obtain ⟨f,hf,he⟩ := h
  let g (p : List ℕ × List ℕ) :=
    bif p.1.length == 0 then true else f (p.1.getD 0 0, p.1.tail, p.2.tail)
  have hg : Computable g := by
    exact Computable.cond
      (Primrec.beq.to_comp.comp (Computable.list_length.comp .fst) (.const 0)) (.const true)
      (hf.comp (((Primrec.list_getD 0).to_comp.comp .fst (.const 0)).pair
        ((Primrec.list_tail.to_comp.comp .fst).pair (Primrec.list_tail.to_comp.comp .snd))))
  have step (x y : B) (n : ℕ) :
      g (pref x (n+1),pref y (n+1)) =
        f (x 0,pref (fun i => x (i+1)) n,pref (fun i => y (i+1)) n) := by
    rw [pref_succ x,pref_succ y]; rfl
  refine ⟨g,hg,fun x => ?_⟩
  refine (he (x 0) (fun i => x (i+1))).trans ?_
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨fun n => Nat.casesOn n 0 y, ?_⟩
    rintro (_|n)
    · rfl
    · rw [step]; exact hy n
  · rintro ⟨y,hy⟩
    exact ⟨fun i => y (i+1),fun n => (step x y n).symm.trans (hy (n+1))⟩

theorem ED.toUnary {R : ℕ → Prop} (h : ED (fun n (_ : B) => R n)) :
    Delta {x : B | R (x 0)} :=
  ⟨ES.toUnary h.1,ES.toUnary (R := fun n => ¬ R n) h.2⟩

end IU924Types

end IU924EffectiveCorePart

section IU924ProjectionPart

namespace IU924Types
open Set

def join (x y : B) : B := fun i => if i % 2 = 0 then x (i/2) else y (i/2)

@[simp] theorem pair_join (x y : B) : pair (join x y) = (x,y) := by
  apply Prod.ext <;> funext i <;> simp only [pair,join]
  · rw [ite_eq_left (by omega),show 2*i/2 = i by omega]
  · rw [ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

def interleave (x y : List ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map fun i => if i % 2 = 0 then x.getD (i/2) 0 else y.getD (i/2) 0

theorem interleave_spec (x y : B) (n : ℕ) :
    interleave (pref x n) (pref y n) n = pref (join x y) n := by
  apply List.map_congr_left
  intro i hi
  have h : i / 2 < n := lt_of_le_of_lt (Nat.div_le_self _ _) (List.mem_range.mp hi)
  rw [get_pref x h,get_pref y h]; rfl

variable {α : Type} [Primcodable α]

theorem interleave_comp {x y : α → List ℕ} {n : α → ℕ} (hx : Primrec x)
    (hy : Primrec y) (hn : Primrec n) : Primrec (fun a => interleave (x a) (y a) (n a)) := by
  apply Primrec.list_map (Primrec.list_range.comp hn)
  unfold Primrec₂
  have hd : Primrec (fun p : α × ℕ => p.2 / 2) := Primrec.nat_div.comp .snd (.const 2)
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const 2)) (.const 0))
    ((Primrec.list_getD 0).comp (hx.comp .fst) hd) ((Primrec.list_getD 0).comp (hy.comp .fst) hd)

/-- Project a single real. The new witness pairs its digits with the digits of
the previous witness. Only length-n prefixes are used at stage n. -/
theorem ES.existsReal {P : α → B → Prop} (h : ES P) :
    ES (fun a x => ∃ y : B, P a (join x y)) := by
  obtain ⟨f,hf,hp⟩ := h
  let g (p : α × List ℕ × List ℕ) :=
    f (p.1, interleave p.2.1 (p.2.2.map fun i => i.unpair.1) p.2.1.length,
      p.2.2.map fun i => i.unpair.2)
  have hg : Computable g := by
    have hx : Primrec (fun p : α × List ℕ × List ℕ => p.2.1) := Primrec.fst.comp .snd
    have hw : Primrec (fun p : α × List ℕ × List ℕ => p.2.2) := Primrec.snd.comp .snd
    have hy := hw.list_map ((Primrec.fst.comp (Primrec.unpair.comp .snd)).to₂)
    have hz := hw.list_map ((Primrec.snd.comp (Primrec.unpair.comp .snd)).to₂)
    exact hf.comp (Primrec.fst.pair
      ((interleave_comp hx hy (Primrec.list_length.comp hx)).pair hz)).to_comp
  have hstep (a : α) (x w : B) (n : ℕ) :
      g (a,pref x n,pref w n) =
        f (a,pref (join x (fun i => (w i).unpair.1)) n, pref (fun i => (w i).unpair.2) n) := by
    simp only [g,pref_len]
    rw [← interleave_spec]
    simp only [pref,List.map_map,Function.comp_def]
  refine ⟨g,hg,fun a x => ?_⟩
  simp only [hp,hstep]
  constructor
  · rintro ⟨y,z,hz⟩
    refine ⟨fun i => Nat.pair (y i) (z i),?_⟩
    simpa only [Nat.unpair_pair] using hz
  · rintro ⟨w,hw⟩
    exact ⟨fun i => (w i).unpair.1,fun i => (w i).unpair.2,hw⟩

end IU924Types

end IU924ProjectionPart

section IU924BoundPart

open Set Function MeasureTheory
namespace IU924Types.Mass

abbrev Test := List ℕ × List ℕ → Bool

def projAll (T : Test) (x : B) : Set B :=
  {y | ∃ z : B, ∀ i, T (pref (join x y) i, pref z i) = true}

def level (T : Test) (x b : B) (n : ℕ) : Set B :=
  {y | ∃ z : B, (∀ i < n, z i ≤ b i) ∧
    ∀ i ≤ n, T (pref (join x y) i, pref z i) = true}

def cut (T : Test) (x b : B) (n : ℕ) : Set B :=
  {y | ∃ z : B, (∀ i < n, z i ≤ b i) ∧
    ∀ i, T (pref (join x y) i, pref z i) = true}

/-- Bounding successive witness coordinates works for outer measure. -/
theorem bounds (μ : Measure B) {q : ENNReal} (T : Test) (x : B)
    (h : q < μ (projAll T x)) :
    ∃ b : B, ∀ n, q < μ (level T x b n) := by
  let A (n : ℕ) := {b : B // q < μ (cut T x b n)}
  have step (n : ℕ) (a : A n) : ∃ c : A (n+1), ∀ i < n, c.val i = a.val i := by
    let d (k i : ℕ) := if i = n then k else a.val i
    have hd (k i : ℕ) (hi : i < n) : d k i = a.val i := ite_eq_right hi.ne
    have mono : Monotone fun k => cut T x (d k) (n+1) := by
      intro j k hj y hy
      obtain ⟨z,hz,ht⟩ := hy
      refine ⟨z,fun i hi => (hz i hi).trans ?_,ht⟩
      by_cases he : i = n <;> simp [d,he,hj]
    have cov : cut T x a.val n ⊆ ⋃ k, cut T x (d k) (n+1) := by
      rintro y ⟨z,hz,ht⟩
      refine mem_iUnion.mpr ⟨z n,z,fun i hi => ?_,ht⟩
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hlt
      · simp [d]
      · rw [hd _ _ hlt]; exact hz i hlt
    have hu := a.property.trans_le (measure_mono cov)
    rw [mono.measure_iUnion] at hu
    obtain ⟨k,hk⟩ := lt_iSup_iff.mp hu
    exact ⟨⟨d k,hk⟩,hd k⟩
  choose f hf using step
  let a : ∀ n, A n := Nat.rec (motive := A)
    ⟨fun _ => 0, by simpa [cut,projAll] using h⟩ f
  have ha (i n : ℕ) (hi : i < n) : (a n).val i = (a (i+1)).val i := by
    induction n,hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hf n (a n) i hn).trans ih
  refine ⟨fun i => (a (i+1)).val i,fun n => (a n).property.trans_le (measure_mono ?_)⟩
  rintro y ⟨z,hz,ht⟩
  exact ⟨z,fun i hi => (hz i hi).trans_eq (ha i n hi),fun i _ => ht i⟩

theorem pref_equal {x y : B} {n : ℕ} (h : ∀ i < n, x i = y i) : pref x n = pref y n :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem prefix_open (a : B) (n : ℕ) :
    IsOpen {b | pref b n = pref a n} := by
  convert PiNat.isOpen_cylinder (fun _ => ℕ) a n using 1
  ext b
  rw [mem_ofPred_eq,PiNat.mem_cylinder_iff]
  exact ⟨fun e i hi => List.map_inj_left.mp e i (List.mem_range.mpr hi),pref_equal⟩

theorem level_open (T : Test) (x b : B) (n : ℕ) : IsOpen (level T x b n) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨z,hz,ht⟩
  refine ⟨_,?_,prefix_open y n,rfl⟩
  intro w hw
  refine ⟨z,hz,fun i hi => ?_⟩
  have e : pref w i = pref y i :=
    (pref_take w hi).symm.trans ((congrArg (List.take i) hw).trans (pref_take y hi))
  rw [← interleave_spec,e,interleave_spec]
  exact ht i hi

theorem recover (T : Test) (x b : B) : (⋂ n, level T x b n) ⊆ projAll T x := by
  intro y hy
  let K : Set B := univ.pi fun i => Iic (b i)
  have hk : IsCompact K := isCompact_univ_pi fun i => (finite_Iic (b i)).isCompact
  let H (n : ℕ) : Set B := {z | ∀ i ≤ n, T (pref (join x y) i, pref z i) = true}
  have hc (n) : IsClosed (H n) := by
    rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
    intro z hz
    refine ⟨_,?_,prefix_open z n,rfl⟩
    intro w hw hw'
    apply hz
    intro i hi
    have e : pref w i = pref z i :=
      (pref_take w hi).symm.trans ((congrArg (List.take i) hw).trans (pref_take z hi))
    rw [← e]; exact hw' i hi
  have hc' (n) : IsCompact (K ∩ H n) := hk.inter_right (hc n)
  have hne (n) : (K ∩ H n).Nonempty := by
    obtain ⟨z,hz,ht⟩ := mem_iInter.mp hy n
    let w : B := fun i => if i < n then z i else 0
    refine ⟨w,fun i _ => ?_,fun i hi => ?_⟩
    · change w i ≤ b i
      unfold w
      split
      · exact hz i ‹_›
      · exact Nat.zero_le _
    · rw [pref_equal (x := w) (y := z) (n := i) (fun j hj => ite_eq_left (hj.trans_le hi))]
      exact ht i hi
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => K ∩ H n) (fun n _ h => ⟨h.1,fun i hi => h.2 i (Nat.le_succ_of_le hi)⟩)
    hne (hc' 0) (fun i => (hc' i).isClosed)
  exact ⟨z,fun i => (mem_iInter.mp hz i).2 i le_rfl⟩

def lower (μ : Measure B) (T : Test) (q : ENNReal) (x : B) :=
  ∃ b : B, ∀ n, q < μ (level T x b n)

theorem lower_inner (μ : Measure B) [IsProbabilityMeasure μ] (T : Test) {q : ENNReal}
    (x : B) (h : lower μ T q x) :
    ∃ S ⊆ projAll T x, MeasurableSet S ∧ q ≤ μ S := by
  obtain ⟨b,hb⟩ := h
  have ha : Antitone (level T x b) := by
    intro i j hij y hy
    obtain ⟨z,hz,ht⟩ := hy
    exact ⟨z,fun k hk => hz k (hk.trans_le hij),fun k hk => ht k (hk.trans hij)⟩
  have hm (n) := (level_open T x b n).measurableSet
  refine ⟨_,recover T x b,MeasurableSet.iInter hm,?_⟩
  rw [ha.measure_iInter (fun i => (hm i).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  exact le_iInf fun n => (hb n).le

end IU924Types.Mass

end IU924BoundPart

section IU924CategoryBoxesPart

/-! Finite cylinders on Baire space. -/
namespace IU924Types.Category
open Set TopologicalSpace

abbrev Word := List ℕ

/-- A cylinder specified by a finite word. -/
def box (u : Word) : Set B := {y | pref y u.length = u}

theorem box_empty : box [] = univ := by
  ext x
  simp [box,pref]

theorem box_nonempty (u : Word) : (box u).Nonempty := by
  let z : B := fun i => u.getD i 0
  refine ⟨z,?_⟩
  change pref z u.length = u
  apply List.ext_getElem (pref_len _ _)
  intro i h hi
  have e : (pref z u.length).getD i 0 = u.getD i 0 := get_pref z hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h] at e
  exact e

theorem box_pref (y : B) (n : ℕ) : box (pref y n) = PiNat.cylinder y n := by
  ext z
  simp only [box,mem_ofPred_eq,List.length_map,List.length_range,PiNat.mem_cylinder_iff,pref,List.map_inj_left,
    List.mem_range]

theorem box_open (u : Word) : IsOpen (box u) := by
  obtain ⟨z,hz⟩ := box_nonempty u
  change pref z u.length = u at hz
  have he := box_pref z u.length
  rw [hz] at he
  rw [he]
  exact PiNat.isOpen_cylinder (E := fun _ => ℕ) z u.length

theorem box_append (u d : Word) : box (u ++ d) ⊆ box u := by
  intro y h
  have he : pref y (u ++ d).length = u ++ d := h
  change pref y u.length = u
  rw [← pref_take y (show u.length ≤ (u ++ d).length by simp),he,List.take_left]

/-- A cylinder may be refined inside an open set with arbitrarily large length. -/
theorem refine_box {U : Set B} (ho : IsOpen U) {y : B} (hy : y ∈ U)
    {u : Word} (hu : y ∈ box u) (m : ℕ) :
    ∃ d : Word, m ≤ (u ++ d).length ∧ box (u ++ d) ⊆ U := by
  obtain ⟨_,⟨z,k,rfl⟩,hyz,hk⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hy ho
  let n := max k (max u.length m)
  have hn : u.length ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have he : u ++ (pref y n).drop u.length = pref y n := by
    have e : (pref y n).take u.length = u := (pref_take y hn).trans hu
    exact (congrArg (· ++ (pref y n).drop u.length) e).symm.trans (List.take_append_drop _ _)
  refine ⟨(pref y n).drop u.length,?_⟩
  rw [he,pref_len,box_pref]
  refine ⟨(le_max_right _ _).trans (le_max_right _ _),fun x hx => hk ?_⟩
  apply PiNat.mem_cylinder_iff.mpr
  intro i hi
  exact (PiNat.mem_cylinder_iff.mp hx i (hi.trans_le (le_max_left _ _))).trans
    (PiNat.mem_cylinder_iff.mp hyz i hi)

end IU924Types.Category

end IU924CategoryBoxesPart

section IU924LevelsPart

open Set Function MeasureTheory IU924Types.Category
namespace IU924Types.Mass

def good (T : Test) (x b : B) (u : Word) :=
  ∃ v : Word, v.length = u.length ∧
    (∀ i < u.length, v.getD i 0 ≤ b i) ∧
    ∀ i ≤ u.length, T (interleave (pref x i) (u.take i) i, v.take i) = true

theorem good_of_level {T : Test} {x b y : B} {n : ℕ} (hy : y ∈ level T x b n) :
    good T x b (pref y n) := by
  obtain ⟨z,hz,ht⟩ := hy
  refine ⟨pref z n,by simp [pref_len],?_,?_⟩
  · rw [pref_len]
    intro i hi
    rw [get_pref z hi]
    exact hz i hi
  · rw [pref_len]
    intro i hi
    rw [pref_take y hi,pref_take z hi,interleave_spec]
    exact ht i hi

theorem box_sub_level {T : Test} {x b : B} {n : ℕ} {u : Word}
    (hu : u.length = n) (hg : good T x b u) : box u ⊆ level T x b n := by
  subst n
  intro y hy
  obtain ⟨v,hv,hb,ht⟩ := hg
  obtain ⟨z,hz⟩ := box_nonempty v
  change pref z v.length = v at hz
  rw [hv] at hz
  refine ⟨z,fun i hi => ?_,fun i hi => ?_⟩
  · rw [← get_pref z hi,hz]
    exact hb i hi
  · have he := ht i hi
    change pref y u.length = u at hy
    have ey : u.take i = pref y i :=
      (congrArg (List.take i) hy).symm.trans (pref_take y hi)
    have ez : v.take i = pref z i :=
      (congrArg (List.take i) hz).symm.trans (pref_take z hi)
    rw [ey,ez,interleave_spec] at he
    exact he

/-- Strictness lets us certify a stage by just finitely many disjoint cylinders. -/
theorem finite_level (T : Test) (x b : B) (μ : Measure B) (q : ENNReal) (n : ℕ) :
    q < μ (level T x b n) ↔
    ∃ l : List Word, (l.Nodup ∧ (∀ u ∈ l, u.length = n) ∧
      q < μ (⋃ u ∈ l, box u)) ∧ ∀ u ∈ l, good T x b u := by
  classical
  constructor
  · intro h
    let t : Set (Finset Word) := {s | ∀ u ∈ s, u.length = n ∧ good T x b u}
    let U (s : Finset Word) := ⋃ u ∈ s, box u
    have hm : Monotone U := fun _ _ h => iUnion₂_subset fun u hu =>
      subset_iUnion₂_of_subset u (h hu) Subset.rfl
    have hd : DirectedOn ((· ⊆ ·) on U) t := by
      intro s hs r hr
      refine ⟨s ∪ r,?_,hm Finset.subset_union_left,hm Finset.subset_union_right⟩
      intro u hu
      exact (Finset.mem_union.mp hu).elim (hs u) (hr u)
    have hs : level T x b n ⊆ ⋃ s ∈ t, U s := by
      intro y hy
      refine mem_iUnion₂.mpr ⟨{pref y n},?_,mem_iUnion₂.mpr
        ⟨pref y n,Finset.mem_singleton_self _,?_⟩⟩
      · intro u hu
        rw [Finset.mem_singleton.mp hu]
        exact ⟨pref_len y n, good_of_level hy⟩
      · simp [box,pref_len]
    have he := h.trans_le (measure_mono hs)
    rw [measure_biUnion_eq_iSup (to_countable _) hd] at he
    obtain ⟨s,hs⟩ := lt_iSup_iff.mp he
    obtain ⟨ht,hq⟩ := lt_iSup_iff.mp hs
    exact ⟨s.toList,⟨s.nodup_toList,fun u hu => (ht u (Finset.mem_toList.mp hu)).1,
      by simpa only [Finset.mem_toList,U] using hq⟩,
      fun u hu => (ht u (Finset.mem_toList.mp hu)).2⟩
  · rintro ⟨l,⟨_,hl,hq⟩,hg⟩
    exact hq.trans_le (measure_mono (iUnion₂_subset fun u hu => box_sub_level (hl u hu) (hg u hu)))

end IU924Types.Mass

end IU924LevelsPart

section IU924EffectiveIndexPart

/-! Arithmetic quantification over arbitrary primitive-codable discrete indices. -/
namespace IU924Types
open Encodable
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem ED.ex' {P : α × β → B → Prop} (h : ED P) :
    ED (fun a x => ∃ b : β, P (a,b) x) := by
  cases isEmpty_or_nonempty β with
  | inl hempty =>
    refine (ED.of_comp (P := fun _ : α => False) (Computable.const false)
      (fun _ => by simp)).of_iff ?_
    exact fun _ _ => ⟨False.elim,fun ⟨b,_⟩ => isEmptyElim b⟩
  | inr hne =>
    obtain ⟨d⟩ := hne
    let g (p : α × ℕ) := (p.1,(decode (α := β) p.2).getD d)
    have hg : Computable g :=
      Computable.fst.pair ((Computable.decode.comp .snd).option_getD (.const d))
    refine (h.pull hg).ex.of_iff ?_
    intro a x
    constructor
    · exact fun ⟨n,hn⟩ => ⟨_,hn⟩
    · rintro ⟨b,hb⟩
      exact ⟨encode b,by simpa [g] using hb⟩

theorem ED.all' {P : α × β → B → Prop} (h : ED P) :
    ED (fun a x => ∀ b : β, P (a,b) x) :=
  h.neg.ex'.neg.of_iff fun _ _ => by simp

private theorem ES.prefixTest {n : α → ℕ} (hn : Computable n)
    {f : α × List ℕ → Bool} (hf : Computable f) :
    ES (fun a x => f (a,pref x (n a)) = true) := by
  let g (p : α × List ℕ × List ℕ) :=
    bif p.2.1.length == n p.1 then f (p.1,p.2.1) else true
  have hg : Computable g := by
    have hx : Computable (fun p : α × List ℕ × List ℕ => p.2.1) := Computable.fst.comp .snd
    exact Computable.cond (Primrec.beq.to_comp.comp (Computable.list_length.comp hx)
      (hn.comp .fst)) (hf.comp (Computable.fst.pair hx)) (.const true)
  refine ⟨g,hg,fun a x => ?_⟩
  constructor
  · intro h
    refine ⟨fun _ => 0,fun m => ?_⟩
    by_cases hm : m = n a
    · simp [g,pref_len,hm,h]
    · simp [g,pref_len,hm]
  · rintro ⟨_,h⟩
    simpa [g,pref_len] using h (n a)

theorem ED.prefixTest {n : α → ℕ} (hn : Computable n)
    {f : α × List ℕ → Bool} (hf : Computable f) :
    ED (fun a x => f (a,pref x (n a)) = true) :=
  ⟨ES.prefixTest hn hf,(ES.prefixTest hn (Primrec.not.to_comp.comp hf)).of_iff
    fun _ _ => by simp⟩

theorem ED.atEq {i m : α → ℕ} (hi : Computable i) (hm : Computable m) :
    ED (fun a x => x (i a) = m a) := by
  have hf : Computable (fun p : α × List ℕ => p.2.getD (i p.1) 0 == m p.1) :=
    Primrec.beq.to_comp.comp ((Primrec.list_getD 0).to_comp.comp .snd (hi.comp .fst))
      (hm.comp .fst)
  refine (ED.prefixTest (Computable.succ.comp hi) hf).of_iff fun a x => ?_
  simp only [beq_iff_eq,get_pref x (Nat.lt_succ_self (i a))]

theorem ED.prefEq {n : α → ℕ} {u : α → List ℕ} (hn : Computable n) (hu : Computable u) :
    ED (fun a x => pref x (n a) = u a) := by
  have hf : Computable (fun p : α × List ℕ => decide (p.2 = u p.1)) :=
    Primrec.eq.decide.to_comp.comp .snd (hu.comp .fst)
  exact (ED.prefixTest hn hf).of_iff fun _ _ => by simp

end IU924Types
#print axioms IU924Types.ED.ex'
#print axioms IU924Types.ED.all'
#print axioms IU924Types.ED.prefixTest
#print axioms IU924Types.ED.atEq
#print axioms IU924Types.ED.prefEq

end IU924EffectiveIndexPart

section IU924EffectivePart

/-!
The effective algebra for §9.2.4. The primitive closed presentations and
the row relation use the same lightface pointclass as the conclusions.
-/
namespace IU924Types
open Set
variable {A C : Set B} {α β : Type} [Primcodable α] [Primcodable β]

theorem Delta.uniform (h : Delta A) : ED (fun (_ : α) x => x ∈ A) :=
  Delta.toED (P := fun x => x ∈ A) h

theorem Delta.compl (h : Delta A) : Delta Aᶜ :=
  ⟨h.2,by rw [compl_compl]; exact h.1⟩

theorem Delta.inter (h : Delta A) (k : Delta C) : Delta (A ∩ C) :=
  (h.uniform.and k.uniform).toDelta ()

theorem Delta.union (h : Delta A) (k : Delta C) : Delta (A ∪ C) :=
  (h.uniform.or k.uniform).toDelta ()

theorem delta_univ : Delta (Set.univ : Set B) :=
  (ED.of_comp (P := fun _ : Unit => True) (Computable.const true) (by simp)).toDelta ()

theorem delta_empty : Delta (∅ : Set B) := by simpa using delta_univ.compl

theorem RecClosed.delta (h : RecClosed A) : Delta A := by
  obtain ⟨f,hf,he⟩ := h
  have htest : ED (fun a : Unit × ℕ => fun x => f (pref x a.2) = true) :=
    ED.prefixTest Computable.snd (hf.comp .snd)
  exact (htest.all.of_iff (Q := fun _ x => x ∈ A) fun _ x => (he x).symm).toDelta ()

/-- The new test at n reads the old test at n/2. The index bound ensures
that every digit necessary for that test is present. -/
theorem ES.reindex {P : α → B → Prop} (h : ES P) {r : ℕ → ℕ}
    (hr : Primrec r) (hb : ∀ i, r i ≤ 2*i+1) :
    ES (fun a (x : B) => P a (fun i => x (r i))) := by
  obtain ⟨f,hf,he⟩ := h
  let g (p : α × List ℕ × List ℕ) :=
    let m := p.2.1.length / 2
    f (p.1,(List.range m).map (fun i => p.2.1.getD (r i) 0),p.2.2.take m)
  have hg : Computable g := by
    have hx : Primrec (fun p : α × List ℕ × List ℕ => p.2.1) := Primrec.fst.comp .snd
    have hm := Primrec.nat_div.comp (Primrec.list_length.comp hx) (Primrec.const 2)
    have hxs := (Primrec.list_range.comp hm).list_map
      (((Primrec.list_getD 0).comp (hx.comp .fst) (hr.comp .snd)).to₂)
    exact hf.comp (Primrec.fst.pair (hxs.pair
      (Primrec.list_take.comp hm (Primrec.snd.comp .snd)))).to_comp
  have step (a : α) (x y : B) (n : ℕ) :
      g (a,pref x n,pref y n) =
        f (a,pref (fun i => x (r i)) (n/2),pref y (n/2)) := by
    have eq : (List.range (n/2)).map (fun i => (pref x n).getD (r i) 0) =
        pref (fun i => x (r i)) (n/2) := by
      apply List.map_congr_left
      intro i hi
      have := List.mem_range.mp hi
      exact get_pref x (lt_of_le_of_lt (hb i) (by omega))
    simp only [g,pref_len,eq,pref_take y (Nat.div_le_self n 2)]
  refine ⟨g,hg,fun a x => ?_⟩
  simp only [he]
  apply exists_congr
  intro y
  exact ⟨fun hy n => (step a x y n).trans (hy _),fun hy n => by
    simpa only [step,show 2*n/2=n by omega] using hy (2*n)⟩

theorem ED.reindex {P : α → B → Prop} (h : ED P) {r : ℕ → ℕ}
    (hr : Primrec r) (hb : ∀ i, r i ≤ 2*i+1) :
    ED (fun a (x : B) => P a (fun i => x (r i))) :=
  ⟨h.1.reindex hr hb,h.2.reindex hr hb⟩

theorem Delta.fst (h : Delta A) : Delta {x | (pair x).1 ∈ A} :=
  (h.uniform.reindex (Primrec.nat_mul.comp (.const 2) .id) (fun _ => Nat.le_succ _)).toDelta ()

theorem Delta.snd (h : Delta A) : Delta {x | (pair x).2 ∈ A} :=
  (h.uniform.reindex (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))
    (fun _ => le_rfl)).toDelta ()

/-- Compare two adjacent digits after any computable transformation. -/
theorem ED.adjacent [DecidableEq β] {f : ℕ → β} (hf : Computable f)
    {i : α → ℕ} (hi : Computable i) :
    ED (fun a x => f (x (i a)) = f (x (i a + 1))) := by
  have ht : Computable (fun p : α × List ℕ =>
      decide (f (p.2.getD (i p.1) 0) = f (p.2.getD (i p.1+1) 0))) :=
    Primrec.eq.decide.to_comp.comp
      (hf.comp ((Primrec.list_getD 0).to_comp.comp .snd (hi.comp .fst)))
      (hf.comp ((Primrec.list_getD 0).to_comp.comp .snd (Computable.succ.comp (hi.comp .fst))))
  refine (ED.prefixTest (Computable.succ.comp (Computable.succ.comp hi)) ht).of_iff ?_
  intro a x
  simp only [decide_eq_true_eq,get_pref x (show i a < i a + 2 by omega),
    get_pref x (Nat.lt_succ_self (i a + 1))]

theorem db_eq : DB (fun x y => x = y) := by
  have h := ED.adjacent Computable.id
    (show Computable (fun a : Unit × ℕ => 2*a.2) from
      Primrec.nat_mul.to_comp.comp (.const 2) .snd)
  exact (h.all.of_iff (Q := fun _ x => (pair x).1 = (pair x).2)
    fun _ _ => funext_iff.symm).toDelta ()

theorem db_const (n : ℕ) : DB (fun _ y => (fun _ => n) = y) := by
  have h := ED.atEq (show Computable (fun a : Unit × ℕ => 2*a.2+1) from
    Computable.succ.comp (Primrec.nat_mul.to_comp.comp (.const 2) .snd)) (.const n)
  exact (h.all.of_iff (Q := fun _ x => (fun _ => n) = (pair x).2)
    fun _ _ => funext_iff.symm.trans eq_comm).toDelta ()

theorem DW.proj {R : W → W → Prop} (h : DW R) :
    DB (fun x y => R (proj x) (proj y)) := by
  let r (i : ℕ) := 2*i - i%2
  have hr : Primrec r := Primrec.nat_sub.comp (Primrec.nat_mul.comp (.const 2) .id)
    (Primrec.nat_mod.comp .id (.const 2))
  have hb (i : ℕ) : r i ≤ 2*i+1 := by unfold r; omega
  have h₁ (x : B) : (pair (fun i => x (r i))).1 = (pair (pair x).1).1 := by
    funext i
    change x (r (2*i)) = x (2*(2*i))
    congr 1; unfold r; omega
  have h₂ (x : B) : (pair (fun i => x (r i))).2 = (pair (pair x).2).1 := by
    funext i
    change x (r (2*i+1)) = x (2*(2*i)+1)
    congr 1; unfold r; omega
  unfold DW at h
  unfold DB IU924Types.proj
  simpa only [Set.mem_ofPred_eq,h₁,h₂] using (h.uniform.reindex hr hb).toDelta ()

theorem DW.pull {R : W → W → Prop} {N : Set B} (h : DW R) (hN : RecClosed N) :
    DB (Pull N R) :=
  Delta.union db_eq (hN.delta.fst.inter (hN.delta.snd.inter h.proj))

/-- A finite set of naturals omits every point from some cutoff onward. -/
theorem ED.finite {P : α × ℕ → B → Prop} (h : ED P) :
    ED (fun a x => {i | P (a,i) x}.Finite) := by
  let g (p : (α × ℕ) × ℕ) := (p.1.1,p.1.2+p.2)
  have hg : Computable g := (Primrec.fst.comp .fst).pair
    (Primrec.nat_add.comp (Primrec.snd.comp .fst) .snd) |>.to_comp
  refine (h.neg.pull hg).all.ex.of_iff ?_
  intro a x
  rw [Set.finite_iff_bddAbove]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,fun i hi => ?_⟩
    by_contra! hlt
    apply hm (i-m)
    change P (a,m+(i-m)) x
    rwa [Nat.add_sub_of_le hlt.le]
  · rintro ⟨m,hm⟩
    refine ⟨m+1,fun i hi => ?_⟩
    have hle : m+1+i ≤ m := hm hi
    omega

/-- Eventual agreement in all but finitely many rows, compiled using
two finite-set tests and a primitive recursive digit comparison. -/
theorem dw_F : DW F := by
  let i (p : (Unit × ℕ) × ℕ) := 2 * Nat.pair p.1.2 p.2
  have hi : Computable i :=
    (Primrec.nat_mul.comp (.const 2)
      (Primrec₂.natPair.comp (Primrec.snd.comp .fst) .snd)).to_comp
  let b (n : ℕ) := n % 2 == 1
  have hb : Computable b :=
    (Primrec.beq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 1)).to_comp
  exact ((ED.adjacent hb hi).neg.finite.neg.finite).toDelta ()

end IU924Types

#print axioms IU924Types.Delta.union
#print axioms IU924Types.Delta.inter
#print axioms IU924Types.Delta.compl
#print axioms IU924Types.delta_univ
#print axioms IU924Types.RecClosed.delta
#print axioms IU924Types.Delta.fst
#print axioms IU924Types.Delta.snd
#print axioms IU924Types.db_eq
#print axioms IU924Types.db_const
#print axioms IU924Types.DW.proj
#print axioms IU924Types.DW.pull
#print axioms IU924Types.dw_F

end IU924EffectivePart

section IU924GoodPart

/-! Effective verification of a cylinder certificate and a finite list of them. -/
namespace IU924Types.Mass
open IU924Types.Category

private theorem guardED {α : Type} [Primcodable α] {P Q : α → B → Prop}
    (hp : ED P) (hq : ED Q) : ED (fun a x => P a x → Q a x) :=
  (hp.neg.or hq).of_iff fun _ _ => imp_iff_not_or.symm

private abbrev Param := (Word × Word) × ℕ

private theorem digitBound :
    ED (fun p : Param => fun w => p.1.2.getD p.2 0 ≤ (pair w).2 p.2) := by
  have ht : Computable (fun q : Param × Word =>
      decide (q.1.1.2.getD q.1.2 0 ≤ q.2.getD q.1.2 0)) :=
    (Primrec.nat_le.decide.comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp .fst))
        (Primrec.snd.comp .fst))
      ((Primrec.list_getD 0).comp .snd (Primrec.snd.comp .fst))).to_comp
  have hr : Primrec (fun i : ℕ => 2*i+1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)
  have he := (ED.prefixTest (Computable.succ.comp Computable.snd) ht).reindex hr
    (fun _ => le_rfl)
  refine he.of_iff ?_
  intro p w
  simp only [decide_eq_true_eq,get_pref _ (Nat.lt_succ_self p.2)]
  rfl

private theorem digitTest {T : Test} (hT : Computable T) :
    ED (fun p : Param => fun w =>
      T (interleave (pref (pair w).1 p.2) (p.1.1.take p.2) p.2,p.1.2.take p.2) = true) := by
  have ht : Computable (fun q : Param × Word =>
      T (interleave q.2 (q.1.1.1.take q.1.2) q.1.2,q.1.1.2.take q.1.2)) := by
    have hi : Primrec (fun q : Param × Word => q.1.2) := Primrec.snd.comp .fst
    have hu := Primrec.list_take.comp hi (Primrec.fst.comp (Primrec.fst.comp .fst))
    have hv := Primrec.list_take.comp hi (Primrec.snd.comp (Primrec.fst.comp .fst))
    exact hT.comp ((interleave_comp .snd hu hi).pair hv).to_comp
  exact (ED.prefixTest Computable.snd ht).reindex (Primrec.nat_mul.comp (.const 2) .id)
    (fun _ => Nat.le_succ _)

/-- The first component supplies the input to T. The second supplies the
coordinate bounds for an existentially quantified finite witness. -/
theorem good_ed {T : Test} (hT : Computable T) :
    ED (fun u w => good T (pair w).1 (pair w).2 u) := by
  have hl : Primrec (fun p : Word × Word => p.1.length) := Primrec.list_length.comp .fst
  have he : PrimrecPred (fun p : Word × Word => p.2.length = p.1.length) :=
    Primrec.eq.comp (Primrec.list_length.comp .snd) hl
  have hlt : PrimrecPred (fun p : Param => p.2 < p.1.1.length) :=
    Primrec.nat_lt.comp .snd (hl.comp .fst)
  have hle : PrimrecPred (fun p : Param => p.2 ≤ p.1.1.length) :=
    Primrec.nat_le.comp .snd (hl.comp .fst)
  exact ((ED.of_primrec he).and
    ((guardED (ED.of_primrec hlt) digitBound).all.and
      (guardED (ED.of_primrec hle) (digitTest hT)).all)).ex'

theorem list_ed {T : Test} (hT : Computable T) :
    ED (fun l : List Word => fun w => ∀ u ∈ l, good T (pair w).1 (pair w).2 u) := by
  have hg : Computable (fun p : List Word × ℕ => p.1.getD p.2 []) :=
    (Primrec.list_getD []).to_comp
  have hl : PrimrecPred (fun p : List Word × ℕ => p.2 < p.1.length) :=
    Primrec.nat_lt.comp .snd (Primrec.list_length.comp .fst)
  refine (guardED (ED.of_primrec hl) ((good_ed hT).pull hg)).all.of_iff ?_
  intro l w
  constructor
  · intro h u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using h i hi
  · intro h i hi
    apply h
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi

end IU924Types.Mass
#print axioms IU924Types.Mass.good_ed
#print axioms IU924Types.Mass.list_ed

end IU924GoodPart

section IU924MixturePart

/-! The geometric probability mixture for the mixed section test in §9.2.4.
Its value on every set is the countable sum of its weighted outer measures. -/

open MeasureTheory Set
open scoped ENNReal

namespace IU924Types

noncomputable def mix (μ : ℕ → Law) : Law :=
  ⟨Measure.sum (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ (n + 1) • (μ n : Measure B)), by
    constructor
    simp only [Measure.sum_apply_of_countable, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top⟩

theorem mix_apply (μ : ℕ → Law) (s : Set B) :
    (mix μ : Measure B) s =
      ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (μ n : Measure B) s := by
  simp only [mix, ProbabilityMeasure.coe_mk, Measure.sum_apply_of_countable, Measure.smul_apply,
    smul_eq_mul]

/-- No measurability of the section is required. -/
theorem mix_pos (μ : ℕ → Law) (s : Set B) :
    0 < (mix μ : Measure B) s ↔ ∃ n, 0 < (μ n : Measure B) s := by
  rw [mix_apply]
  constructor
  · intro h
    by_contra! h0
    have hz : ∀ n, (μ n : Measure B) s = 0 := fun n => nonpos_iff_eq_zero.mp (h0 n)
    simp [hz] at h
  · rintro ⟨n, hn⟩
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum n)
    exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)) hn.ne'

end IU924Types

#print axioms IU924Types.mix_pos

end IU924MixturePart

section IU924MixtureCutsPart

/-! Integer certificates for strict lower cuts of the mixture.
A finite list contains the numerators for the first few weighted summands.
Every entry uses denominator `d + 1`. An entry of zero needs no oracle test.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace IU924Types.Mixture

private theorem list_sum_cast (l : List ℕ) :
    (l.sum : ℝ) = ∑ i ∈ range l.length, (l.getD i 0 : ℝ) := by
  have hl : (List.ofFn fun i : Fin l.length => l.getD i 0) = l := by
    have h : (fun i : Fin l.length => l.getD i 0) = (fun i : Fin l.length => l[i.val]) := by
      funext i
      simp [List.getD_eq_getElem?_getD, i.isLt]
    rw [h, List.ofFn_getElem]
  rw [sum_range, ← Nat.cast_sum]
  exact congrArg Nat.cast (congrArg List.sum hl.symm |>.trans List.sum_ofFn)

private theorem cut_integer (a b d k : ℕ) :
    a * (d + 1) < k * (b + 1) ↔ ((a : ℝ) / (b + 1)) * (d + 1) < (k : ℝ) := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < b + 1)]
  exact_mod_cast Iff.rfl

private theorem finite_cut (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : ℕ) :
    (∃ m : ℕ, (a : ℝ) / (b + 1) < ∑ i ∈ range m, w i) ↔
    ∃ (d : ℕ) (l : List ℕ), a * (d + 1) < l.sum * (b + 1) ∧
      ∀ i : ℕ, l.getD i 0 = 0 ∨ (l.getD i 0 : ℝ) < w i * (d + 1) := by
  constructor
  · rintro ⟨m, hm⟩
    let S := ∑ i ∈ range m, w i
    let r := (a : ℝ) / (b + 1)
    have he : 0 < S - r := sub_pos.mpr hm
    obtain ⟨d, hd⟩ := exists_nat_gt ((m : ℝ) / (S - r))
    have hm' : (m : ℝ) < ((d : ℝ) + 1) * (S - r) :=
      (div_lt_iff₀ he).mp (hd.trans (lt_add_one _))
    let c := fun i => ⌈w i * ((d : ℝ) + 1)⌉₊ - 1
    let l := List.ofFn (fun i : Fin m => c i)
    have hget (i : ℕ) : l.getD i 0 = if i < m then c i else 0 := by
      by_cases h : i < m <;> simp [l, List.getD_eq_getElem?_getD, h]
    refine ⟨d, l, (cut_integer a b d l.sum).mpr ?_, ?_⟩
    · have he' : S * (d + 1) ≤ (l.sum : ℝ) + m := by
        rw [list_sum_cast, show l.length = m from List.length_ofFn, show S = _ from rfl, sum_mul]
        calc
          _ ≤ ∑ i ∈ range m, ((l.getD i 0 : ℝ) + 1) := by
              apply sum_le_sum
              intro i hi
              rw [hget, ite_eq_left (mem_range.mp hi)]
              apply (Nat.le_ceil _).trans
              have hcc : ⌈w i * ((d : ℝ) + 1)⌉₊ ≤ c i + 1 := by
                dsimp only [c]
                omega
              exact_mod_cast hcc
          _ = _ := by simp [sum_add_distrib]
      change r * (d + 1) < (l.sum : ℝ)
      linarith only [hm', he']
    · intro i
      rw [hget]
      by_cases hi : i < m
      · rw [ite_eq_left hi]
        by_cases hc : c i = 0
        · exact .inl hc
        · right
          rw [← Nat.lt_ceil]
          dsimp only [c] at *
          omega
      · rw [ite_eq_right hi]
        exact .inl rfl
  · rintro ⟨d, l, hsum, htest⟩
    refine ⟨l.length, ?_⟩
    have h := (cut_integer a b d l.sum).mp hsum
    rw [list_sum_cast] at h
    apply (mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < d + 1)).mp
    rw [sum_mul]
    apply h.trans_le
    apply sum_le_sum
    intro i _
    rcases htest i with hi | hi
    · rw [hi, Nat.cast_zero]
      exact mul_nonneg (hw i) (by positivity)
    · exact hi.le

private theorem cut_real (a b : ℕ) {x : ℝ≥0∞} (hx : x ≠ ∞) :
    (a : ℝ≥0∞) / (b + 1) < x ↔ (a : ℝ) / (b + 1) < x.toReal := by
  rw [← ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (ENNReal.natCast_ne_top a)
    (by positivity)) hx, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_add (ENNReal.natCast_ne_top b) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one]

private theorem weighted_cut (i k d : ℕ) {x : ℝ≥0∞} (hx : x ≠ ∞) :
    ((↑(k * 2 ^ (i + 1) : ℕ) : ℝ≥0∞) / (d + 1) < x) ↔
    (k : ℝ) < ((2⁻¹ : ℝ≥0∞) ^ (i + 1) * x).toReal * (d + 1) := by
  rw [cut_real _ _ hx, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  field_simp

/-- Uniform positive cuts of a summable family reduce to finitely many
integer inequalities. This also applies to arbitrary nonnegative series. -/
theorem sum_cut (w : ℕ → ℝ≥0∞) (hw : ∀ i, w i ≠ ∞) (a b : ℕ) :
    (a : ℝ≥0∞) / (b + 1) < ∑' i, w i ↔
    ∃ (d : ℕ) (l : List ℕ), a * (d + 1) < l.sum * (b + 1) ∧
      ∀ i : ℕ, l.getD i 0 = 0 ∨ (l.getD i 0 : ℝ≥0∞) / (d + 1) < w i := by
  rw [ENNReal.tsum_eq_iSup_nat, lt_iSup_iff]
  refine Iff.trans ?_ ((finite_cut (fun i => (w i).toReal)
    (fun _ => ENNReal.toReal_nonneg) a b).trans ?_)
  · apply exists_congr
    intro m
    have hw' : ∀ i ∈ range m, w i ≠ ∞ := fun i _ => hw i
    rw [cut_real a b (ENNReal.sum_ne_top.mpr hw'), ENNReal.toReal_sum hw']
  · apply exists_congr
    intro d
    apply exists_congr
    intro l
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    rw [cut_real _ _ (hw i), div_lt_iff₀ (by positivity : (0:ℝ) < d + 1)]

/-- One finite list and one denominator suffice for any strict lower cut.
The component tests have exactly the denominator convention of `Uniform`. -/
theorem mix_cut (μ : ℕ → Law) (s : Set B) (a b : ℕ) :
    (a : ℝ≥0∞) / (b + 1) < (mix μ : Measure B) s ↔
    ∃ (d : ℕ) (l : List ℕ), a * (d + 1) < l.sum * (b + 1) ∧
      ∀ i : ℕ, l.getD i 0 = 0 ∨
        (↑(l.getD i 0 * 2 ^ (i + 1) : ℕ) : ℝ≥0∞) / (d + 1) < (μ i : Measure B) s := by
  let w (i : ℕ) := (2⁻¹ : ℝ≥0∞) ^ (i + 1) * (μ i : Measure B) s
  have hw (i : ℕ) : w i ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))) (measure_ne_top _ _)
  rw [mix_apply, sum_cut w hw]
  apply exists_congr
  intro d
  apply exists_congr
  intro l
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [cut_real _ _ (hw i), div_lt_iff₀ (by positivity : (0:ℝ) < d + 1)]
  exact or_congr_right (weighted_cut i (l.getD i 0) d (measure_ne_top (μ i : Measure B) s)).symm

end IU924Types.Mixture

#print axioms IU924Types.Mixture.mix_cut

end IU924MixtureCutsPart

section IU924MixtureUniformPart

/-! Effective cylinder cuts, including the geometric mixture in §9.2.4.
All arithmetic on the finite certificate is primitive recursive. -/

open MeasureTheory
open scoped ENNReal

namespace IU924Types

namespace Mixture

abbrev Query := ℕ × List ℕ × ℕ × ℕ

def lower (μ : ℕ → Law) (q : Query) : Prop :=
  (q.2.2.1 : ℝ≥0∞) / (q.2.2.2 + 1) <
    (μ q.1 : Measure B) {y | pref y q.2.1.length = q.2.1}

def coded (μ : ℕ → Law) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (u : List ℕ) (a b : ℕ), k = Encodable.encode (n,u,a,b) ∧
    lower μ (n,u,a,b)

theorem coded_encode (μ : ℕ → Law) (q : Query) :
    coded μ (Encodable.encode q) ↔ lower μ q := by
  constructor
  · rintro ⟨n,u,a,b,h,hq⟩
    rw [Encodable.encode_injective h]
    exact hq
  · exact fun h => ⟨q.1,q.2.1,q.2.2.1,q.2.2.2,rfl,h⟩

theorem lower_ed {μ : ℕ → Law} (h : Uniform μ) :
    ED (fun q (_ : B) => lower μ q) := by
  have ht := ED.fromUnary (R := coded μ) h
  exact (ht.pull (Primrec.encode (α := Query)).to_comp).of_iff
    fun q _ => coded_encode μ q

theorem uniform_of_lower {μ : ℕ → Law} (h : ED (fun q (_ : B) => lower μ q)) :
    Uniform μ := by
  have hs : PrimrecPred (fun z : ℕ × Query => z.1 = Encodable.encode z.2) :=
    Primrec.eq.comp .fst (Primrec.encode.comp .snd)
  have ht := ((ED.of_primrec hs).and (h.pull (.snd (α := ℕ)))).ex'
  refine ED.toUnary (R := coded μ) (ht.of_iff ?_)
  intro k _
  constructor
  · rintro ⟨⟨n,u,a,b⟩,hk,hq⟩
    exact ⟨n,u,a,b,hk,hq⟩
  · rintro ⟨n,u,a,b,hk,hq⟩
    exact ⟨(n,u,a,b),hk,hq⟩

private theorem prSum : Primrec (fun l : List ℕ => l.sum) := by
  have hh : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 + p.2) :=
    (Primrec.nat_add.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  exact (Primrec.list_foldl .id (.const 0) hh).of_eq fun _ => List.sum_eq_foldl.symm

private theorem prPow : Primrec (fun i : ℕ => 2 ^ i) := by
  have hh : Primrec₂ (fun (_ : ℕ) (k : ℕ) => k * 2) :=
    (Primrec.nat_mul.comp .snd (.const 2)).to₂
  apply (Primrec.nat_rec₁ 1 hh).of_eq
  intro i
  induction i with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]

/-- Compile the arithmetic certificate against an arbitrary uniformly
effective family of lower-cut queries. -/
theorem cert_ed {α : Type} [Primcodable α] {a b : α → ℕ} (ha : Primrec a) (hb : Primrec b)
    {P : α → ℕ → ℕ → ℕ → Prop}
    (hP : ED (fun z : α × ℕ × ℕ × ℕ => fun _ : B => P z.1 z.2.1 z.2.2.1 z.2.2.2)) :
    ED (fun q (_ : B) =>
      ∃ (d : ℕ) (l : List ℕ), a q * (d + 1) < l.sum * (b q + 1) ∧
        ∀ i : ℕ, l.getD i 0 = 0 ∨ P q i (l.getD i 0) d) := by
  have ht : PrimrecPred (fun z : α × ℕ × List ℕ =>
      a z.1 * (z.2.1 + 1) < z.2.2.sum * (b z.1 + 1)) :=
    Primrec.nat_lt.comp
      (Primrec.nat_mul.comp (ha.comp .fst) (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 1)))
      (Primrec.nat_mul.comp (prSum.comp (Primrec.snd.comp .snd))
        (Primrec.nat_add.comp (hb.comp .fst) (.const 1)))
  have hk : Primrec (fun z : (α × ℕ × List ℕ) × ℕ => z.1.2.2.getD z.2 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp .fst)) .snd
  have ht' := ED.of_primrec (Primrec.eq.comp hk (.const 0))
  have hq := hP.pull (Primrec.pair (Primrec.fst.comp .fst)
    (.pair .snd (.pair hk (Primrec.fst.comp (Primrec.snd.comp .fst))))).to_comp
  have h := ((ED.of_primrec ht).and (ht'.or hq).all).ex'
  refine h.of_iff ?_
  intro q _
  exact Prod.exists

end Mixture

open Mixture in
/-- The geometric mixture preserves the precise coded lower cuts in `Uniform`. -/
theorem mix_uniform {μ : ℕ → Law} (hμ : Uniform μ) : Uniform (fun _ => mix μ) := by
  have ht : Primrec (fun z : Query × ℕ × ℕ × ℕ =>
      (z.2.1, z.1.2.1, z.2.2.1 * 2 ^ (z.2.1 + 1), z.2.2.2)) :=
    .pair (Primrec.fst.comp .snd) (.pair (Primrec.fst.comp (Primrec.snd.comp .fst)) (.pair
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp .snd))
        (prPow.comp (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 1))))
      (Primrec.snd.comp (Primrec.snd.comp .snd))))
  have hq := (lower_ed hμ).pull ht.to_comp
  have hh := cert_ed (α := Query) (a := fun q => q.2.2.1) (b := fun q => q.2.2.2)
    (Primrec.fst.comp (Primrec.snd.comp .snd)) (Primrec.snd.comp (Primrec.snd.comp .snd))
    (P := fun q i k d => lower μ (i, q.2.1, k * 2 ^ (i + 1), d)) hq
  exact uniform_of_lower (hh.of_iff fun q _ => (mix_cut μ
    {y | pref y q.2.1.length = q.2.1} q.2.2.1 q.2.2.2).symm)

end IU924Types

#print axioms IU924Types.mix_uniform

end IU924MixtureUniformPart

section IU924MixtureCylPart

/-! Effective strict lower cuts for equal-level finite unions of cylinders.
The list certificate checks the common level and uniqueness of the words.
-/

open MeasureTheory Set
open scoped ENNReal

namespace IU924Types

open Category
namespace Mixture

abbrev Request := ℕ × ℕ × ℕ × List Word

private theorem get_eq (l : List Word) {i : ℕ} (hi : i < l.length) :
    l.getD i [] = l.get ⟨i,hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private def piece (l : List Word) (i : ℕ) : Set B :=
  if i < l.length then box (l.getD i []) else ∅

private theorem piece_union (l : List Word) :
    (⋃ u ∈ l, box u) = ⋃ i : ℕ, piece l i := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨u,hu,hx⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
    exact ⟨i,by simpa only [piece,ite_eq_left i.isLt,get_eq l i.isLt] using hx⟩
  · rintro ⟨i,hx⟩
    by_cases hi : i < l.length
    · rw [piece,ite_eq_left hi,get_eq l hi] at hx
      exact ⟨_,l.get_mem ⟨i,hi⟩,hx⟩
    · simp [piece,hi] at hx

private theorem piece_sum (μ : Law) {l : List Word} (hn : l.Nodup)
    {m : ℕ} (hl : ∀ u ∈ l, u.length = m) :
    (μ : Measure B) (⋃ u ∈ l, box u) = ∑' i : ℕ, (μ : Measure B) (piece l i) := by
  rw [piece_union]
  apply measure_iUnion
  · intro i j hij
    by_cases hi : i < l.length
    · by_cases hj : j < l.length
      · change Disjoint (piece l i) (piece l j)
        rw [piece,piece,ite_eq_left hi,ite_eq_left hj,get_eq l hi,get_eq l hj]
        refine Set.disjoint_left.mpr ?_
        intro x hx hy
        have eq (k : Fin l.length) (hk : x ∈ box (l.get k)) : pref x m = l.get k := by
          rw [← hl _ (l.get_mem k)]
          exact hk
        exact hij (congrArg Fin.val (hn.get_inj_iff.mp ((eq ⟨i,hi⟩ hx).symm.trans
          (eq ⟨j,hj⟩ hy))))
      · simp [Function.onFun,piece,hj]
    · simp [Function.onFun,piece,hi]
  · intro i
    unfold piece
    split
    · exact (box_open _).measurableSet
    · exact MeasurableSet.empty

private theorem nodup_ed : ED (fun l : List Word => fun _ : B => l.Nodup) := by
  have hi : Primrec (fun z : List Word × ℕ × ℕ => z.2.1) := Primrec.fst.comp .snd
  have hj : Primrec (fun z : List Word × ℕ × ℕ => z.2.2) := Primrec.snd.comp .snd
  have hl : Primrec (fun z : List Word × ℕ × ℕ => z.1.length) := Primrec.list_length.comp .fst
  have he := Primrec.eq.comp ((Primrec.list_getD ([] : Word)).comp .fst hi)
    ((Primrec.list_getD ([] : Word)).comp .fst hj)
  have hc := (((Primrec.nat_lt.comp hi hl).and (Primrec.nat_lt.comp hj hl)).and he).not.or
    (Primrec.eq.comp hi hj)
  refine (ED.of_primrec hc).all'.of_iff ?_
  intro l _
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h i j hij
    apply Fin.ext
    exact (h (i,j)).resolve_left (fun hh => hh ⟨⟨i.isLt,j.isLt⟩,
      by simpa only [get_eq l i.isLt,get_eq l j.isLt] using hij⟩)
  · intro h z
    apply or_iff_not_imp_left.mpr
    intro hn
    obtain ⟨⟨hi,hj⟩,heq⟩ := not_not.mp hn
    rw [get_eq l hi,get_eq l hj] at heq
    exact congrArg Fin.val (h heq)

private theorem same_ed : ED (fun z : Request => fun _ : B =>
    ∀ u ∈ z.2.2.2, u.length = z.2.2.1) := by
  have hh : PrimrecRel (fun (u : Word) (n : ℕ) => u.length = n) :=
    Primrec.eq.comp (Primrec.list_length.comp .fst) .snd
  exact ED.of_primrec (hh.forall_mem_list.comp
    (Primrec.snd.comp (Primrec.snd.comp .snd)) (Primrec.fst.comp (Primrec.snd.comp .snd)))

private theorem piece_ed {μ : Law} (hμ : Uniform (fun _ => μ)) :
    ED (fun z : Request × ℕ × ℕ × ℕ => fun _ : B =>
      (z.2.2.1 : ℝ≥0∞) / (z.2.2.2 + 1) < (μ : Measure B) (piece z.1.2.2.2 z.2.1)) := by
  have hi : Primrec (fun z : Request × ℕ × ℕ × ℕ => z.2.1) := Primrec.fst.comp .snd
  have hl : Primrec (fun z : Request × ℕ × ℕ × ℕ => z.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have hu := (Primrec.list_getD ([] : Word)).comp hl hi
  have hcode : Primrec (fun z : Request × ℕ × ℕ × ℕ => ((0 : ℕ), z.1.2.2.2.getD z.2.1 [], z.2.2)) :=
    (Primrec.const 0).pair (hu.pair (Primrec.snd.comp .snd))
  have hed := (ED.of_primrec (Primrec.nat_lt.comp hi (Primrec.list_length.comp hl))).and
    ((lower_ed hμ).pull hcode.to_comp)
  refine hed.of_iff ?_
  intro z _
  by_cases hi' : z.2.1 < z.1.2.2.2.length
  · rw [piece,ite_eq_left hi']
    exact and_iff_right hi'
  · simp [piece,hi']

private theorem pieces_ed {μ : Law} (hμ : Uniform (fun _ => μ)) :
    ED (fun t : Request => fun _ : B => (t.1 : ℝ≥0∞) / (t.2.1 + 1) <
      ∑' i : ℕ, (μ : Measure B) (piece t.2.2.2 i)) := by
  have hq := cert_ed (α := Request) (a := fun q => q.1) (b := fun q => q.2.1)
    .fst (Primrec.fst.comp .snd)
    (P := fun q i k d => (k : ℝ≥0∞) / (d + 1) < (μ : Measure B) (piece q.2.2.2 i))
    (piece_ed hμ)
  exact hq.of_iff fun t _ => (sum_cut (fun i => (μ : Measure B) (piece t.2.2.2 i))
    (fun i => measure_ne_top (μ : Measure B) (piece t.2.2.2 i)) t.1 t.2.1).symm

end Mixture

open Mixture in
/-- Exact positive lower cuts for a list of pairwise distinct words of
equal length. The common level and no-repetitions tests are part of the code. -/
theorem ED.cylList {μ : Law} (hμ : Uniform (fun _ => μ)) :
    ED (fun t : ℕ × ℕ × ℕ × List (List ℕ) => fun _ : B =>
      t.2.2.2.Nodup ∧ (∀ u ∈ t.2.2.2, u.length = t.2.2.1) ∧
      (t.1 : ENNReal) / (↑t.2.1 + 1) <
        (μ : Measure B) (⋃ u ∈ t.2.2.2, {y | pref y u.length = u})) := by
  have hl : Primrec (fun t : Request => t.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  refine ((nodup_ed.pull hl.to_comp).and (same_ed.and (pieces_ed hμ))).of_iff ?_
  intro t _
  apply and_congr_right
  intro hn
  apply and_congr_right
  intro hm
  rw [← piece_sum μ hn hm]
  rfl

end IU924Types

#print axioms IU924Types.ED.cylList

end IU924MixtureCylPart

section IU924ProbabilityPart

/-!
The projection of a recursive tree can be tested from below by bounding
the witness coordinates. For a complementary pair of trees the second
tree supplies certificates for nullity of the first.
-/
open MeasureTheory Set
namespace IU924Types
namespace Mass

theorem lower_es {T : Test} (hT : Computable T) {μ : Law}
    (hμ : Uniform (fun _ => μ)) :
    ES (fun p : ℕ × ℕ => lower (μ : Measure B) T ((p.1 : ENNReal)/(p.2 + 1))) := by
  let index : ((ℕ × ℕ) × ℕ) × List Category.Word → ℕ × ℕ × ℕ × List Category.Word :=
    fun t => (t.1.1.1,t.1.1.2,t.1.2,t.2)
  have hi : Computable index :=
    ((Computable.fst.comp (Computable.fst.comp .fst))).pair
      ((Computable.snd.comp (Computable.fst.comp .fst)).pair ((Computable.snd.comp .fst).pair .snd))
  have h := (((ED.cylList hμ).pull hi).and ((list_ed hT).pull .snd)).ex'.all.1.existsReal
  refine h.of_iff fun p x => ?_
  simp only [index,pair_join,lower]
  exact exists_congr fun b => forall_congr' fun n => (finite_level T x b _ _ n).symm

theorem small_den {r : ENNReal} (hr : 0 < r) :
    ∃ n : ℕ, 1 / ((n : ENNReal) + 1) < r := by
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  refine ⟨n,?_⟩
  rw [one_div]
  exact lt_of_le_of_lt (ENNReal.inv_le_inv.mpr le_self_add) hn

theorem pos_iff (μ : Law) (T : Test) (x : B) :
    0 < (μ : Measure B) (projAll T x) ↔
    ∃ n : ℕ, lower (μ : Measure B) T (1 / ((n : ENNReal)+1)) x := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := small_den h
    exact ⟨n,bounds _ T x hn⟩
  · rintro ⟨n,hn⟩
    obtain ⟨S,hs,_,hle⟩ := lower_inner _ T x hn
    exact lt_of_lt_of_le (ENNReal.div_pos one_ne_zero
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.one_ne_top⟩))
      (hle.trans (measure_mono hs))

theorem null_iff (μ : Law) (T : Test) (x : B) {A : Set B} (he : Aᶜ = projAll T x) :
    ¬ 0 < (μ : Measure B) A ↔
    ∀ n : ℕ, lower (μ : Measure B) T ((n : ENNReal) / (n+1)) x := by
  have hd (n : ℕ) : (n : ENNReal)+1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.one_ne_top⟩
  constructor
  · intro h n
    apply bounds
    have hu := measure_union_le (μ := (μ : Measure B)) A Aᶜ
    rw [union_compl_self,measure_univ,nonpos_iff_eq_zero.mp (le_of_not_gt h),zero_add,he] at hu
    refine lt_of_lt_of_le ?_ hu
    rw [ENNReal.div_lt_iff (.inl (by simp)) (.inl (hd n)),one_mul]
    exact (ENNReal.lt_add_right (ENNReal.natCast_ne_top _) one_ne_zero)
  · intro hall hp
    obtain ⟨n,hn⟩ := small_den hp
    obtain ⟨S,hs,ms,hle⟩ := lower_inner _ T x (hall n)
    rw [← he] at hs
    have hu := prob_le_one (μ := (μ : Measure B)) (s := A ∪ S)
    rw [measure_union (disjoint_left.mpr (fun _ ha hs' => hs hs' ha)) ms] at hu
    apply (not_lt_of_ge hu)
    calc
      1 = 1 / ((n : ENNReal)+1) + (n : ENNReal) / (n+1) := by
        rw [ENNReal.div_add_div_same,add_comm 1,ENNReal.div_self (by simp) (hd n)]
      _ ≤ 1 / ((n : ENNReal)+1) + (μ : Measure B) S := add_le_add le_rfl hle
      _ < (μ : Measure B) A + (μ : Measure B) S := by
        rw [add_comm,add_comm ((μ : Measure B) A)]
        exact ENNReal.add_lt_add_left (measure_ne_top _ _) hn

theorem proj_sections {P : B → Set B}
    (h : Sigma {w | (pair w).2 ∈ P (pair w).1}) :
    ∃ T : Test, Computable T ∧ ∀ x, P x = projAll T x := by
  obtain ⟨T,hT,ht⟩ := h
  refine ⟨T,hT,fun x => ?_⟩
  ext y
  simpa only [pair_join,mem_ofPred_eq,projAll] using ht (join x y)

end Mass

open Mass in
theorem probability_test {P : B → Set B} (h : DP P) {μ : Law}
    (hμ : Uniform (fun _ => μ)) : Delta {x | 0 < (μ : Measure B) (P x)} := by
  obtain ⟨T,hT,ht⟩ := proj_sections h.1
  obtain ⟨U,hU,hu⟩ := proj_sections (P := fun x => (P x)ᶜ) h.2
  have hi : Computable (fun p : Unit × ℕ => ((1 : ℕ),p.2)) := (Computable.const 1).pair .snd
  have hj : Computable (fun p : Unit × ℕ => (p.2,p.2)) := Computable.snd.pair .snd
  constructor
  · refine ES.toSigma (P := fun _ : Unit => fun x => 0 < (μ : Measure B) (P x))
      (((lower_es hT hμ).pull hi).existsNat.of_iff ?_) ()
    intro _ x
    rw [ht,Mass.pos_iff]
    simp only [Nat.cast_one]
  · refine ES.toSigma (P := fun _ : Unit => fun x => ¬ 0 < (μ : Measure B) (P x))
      (((lower_es hU hμ).pull hj).forallNat.of_iff ?_) ()
    exact fun _ x => (Mass.null_iff μ U x (hu x)).symm

end IU924Types

#print axioms IU924Types.probability_test

end IU924ProbabilityPart

section IU924CategoryTreePart

/-!
Category witnesses for sections of projections of trees.
A label on (u,v) promises nonmeagerness throughout the input cylinder u,
with witness prefix v. A valid labeling need only pass finite tests and
allow an extension of v after every extension of u.
-/
noncomputable section
namespace IU924Types.Category
open Set Filter Topology TopologicalSpace SectionTree
open scoped Classical

abbrev Test := Word × Word → Bool
abbrev Label := Word → Word → Prop

variable (f : Test) (x : B)

/-- Inputs having a witness extending v. -/
def projection (v : Word) : Set B :=
  {y | ∃ z : B, z ∈ box v ∧ ∀ n, f (pref (join x y) n, pref z n) = true}

theorem projection_nil (y : B) :
    y ∈ projection f x [] ↔ ∃ z : B, ∀ n, f (pref (join x y) n, pref z n) = true := by
  simp [projection,box_empty]

def Fits (u v : Word) : Prop :=
  v.length ≤ u.length ∧
    f (interleave (pref x v.length) (u.take v.length) v.length,v) = true

def Valid (L : Label) : Prop :=
  ∀ u v, L u v → Fits f x u v ∧
    ∀ d : Word, ∃ (i : ℕ) (e : Word), L (u ++ d ++ e) (v ++ [i])

private theorem read {u v : Word} {y : B} (hy : y ∈ box u) (h : v.length ≤ u.length) :
    interleave (pref x v.length) (u.take v.length) v.length = pref (join x y) v.length := by
  have he : u.take v.length = pref y v.length := by
    calc
      _ = (pref y u.length).take v.length := congrArg (List.take v.length) (Eq.symm hy)
      _ = _ := pref_take y h
  rw [he, interleave_spec]

private theorem child {v : Word} {y : B} (hy : y ∈ projection f x v) :
    ∃ i : ℕ, y ∈ projection f x (v ++ [i]) := by
  obtain ⟨z,hz,h⟩ := hy
  refine ⟨z v.length,z,?_,h⟩
  change pref z (v ++ [z v.length]).length = _
  simp only [List.length_append, List.length_singleton, pref, List.range_succ,
    List.map_append, List.map_singleton]
  exact congrArg (· ++ [z v.length]) (show pref z v.length = v from hz)

/-- The maximal labeling used to construct certificates. It need not itself
be effective, as the labels will form a single existential witness. -/
def large (u v : Word) : Prop :=
  v.length ≤ u.length ∧ box u ⊆ support (projection f x v)

theorem valid_large : Valid f x (large f x) := by
  rintro u v ⟨hle,hs⟩
  constructor
  · refine ⟨hle,?_⟩
    obtain ⟨y,hy⟩ := box_nonempty u
    obtain ⟨b,hb,z,hz,hf⟩ :=
      nonempty_of_not_isMeagre (hs hy (box u) (box_open u) hy)
    have h := hf v.length
    rw [read x hb hle]
    rwa [show pref z v.length = v from hz] at h
  · intro d
    obtain ⟨y,hy⟩ := box_nonempty (u ++ d)
    have hnm := hs (box_append u d hy) _ (box_open (u ++ d)) hy
    have hbad := isMeagre_iUnion (fun i : ℕ => exceptional (projection f x (v ++ [i])))
    have hex : ∃ (z : B) (i : ℕ), z ∈ box (u ++ d) ∧
        z ∈ interior (support (projection f x (v ++ [i]))) := by
      by_contra h
      apply hnm
      apply hbad.mono
      rintro z ⟨hz,hp⟩
      obtain ⟨i,hi⟩ := child f x hp
      exact mem_iUnion.mpr ⟨i,hi,fun hit => h ⟨z,i,hz,hit⟩⟩
    obtain ⟨z,i,hz,hi⟩ := hex
    obtain ⟨e,he,hsub⟩ := refine_box isOpen_interior hi hz (v ++ [i]).length
    exact ⟨i,e,he,hsub.trans interior_subset⟩

theorem large_some (hn : ¬ IsMeagre (projection f x [])) : ∃ u, large f x u [] := by
  have hi : (interior (support (projection f x []))).Nonempty := by
    by_contra he
    apply hn
    apply (exceptional (projection f x [])).mono
    intro z hz
    exact ⟨hz,fun hh => he ⟨z,hh⟩⟩
  obtain ⟨y,hy⟩ := hi
  obtain ⟨d,hd,hsub⟩ := refine_box isOpen_interior hy (u := []) (by simp [box_empty]) 0
  exact ⟨[] ++ d,hd,hsub.trans interior_subset⟩

theorem large_empty (hm : IsMeagre (projection f x [])ᶜ) : large f x [] [] := by
  refine ⟨le_rfl,?_⟩
  intro y _ U ho hy h
  apply not_isMeagre_of_isOpen ho ⟨y,hy⟩
  apply (hm.union h).mono
  intro z hz
  by_cases hp : z ∈ projection f x []
  · exact Or.inr ⟨hz,hp⟩
  · exact Or.inl hp

variable (L : Label)

def region (v : Word) : Set B := ⋃ u, ⋃ _ : L u v, box u

theorem region_iff {v : Word} {y : B} :
    y ∈ region L v ↔ ∃ u, L u v ∧ y ∈ box u := by
  simp [region]

/-- A generic input in the region of v also belongs to the region of one child. -/
private def step (v : Word) : Set B :=
  interior (region L v)ᶜ ∪ ⋃ i : ℕ, region L (v ++ [i])

private theorem step_open (v : Word) : IsOpen (step L v) :=
  isOpen_interior.union (isOpen_iUnion fun _ => isOpen_iUnion fun u =>
    isOpen_iUnion fun _ => box_open u)

variable (hL : Valid f x L)
include hL

private theorem step_dense (v : Word) : Dense (step L v) := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨b,hb⟩
  by_cases h : (U ∩ region L v).Nonempty
  · obtain ⟨y,hy,hr⟩ := h
    obtain ⟨u,hl,hbox⟩ := (region_iff L).mp hr
    obtain ⟨d,_,hd⟩ := refine_box ho hy hbox 0
    obtain ⟨i,e,hie⟩ := (hL u v hl).2 d
    obtain ⟨z,hz⟩ := box_nonempty (u ++ d ++ e)
    exact ⟨z,hd (box_append _ _ hz),Or.inr (mem_iUnion.mpr
      ⟨i,(region_iff L).mpr ⟨_,hie,hz⟩⟩)⟩
  · have hu : U ⊆ (region L v)ᶜ := fun y hy hr => h ⟨y,hy,hr⟩
    exact ⟨b,hb,Or.inl (interior_maximal hu ho hb)⟩

private theorem realize {y : B} (hy : ∀ v, y ∈ step L v) (hr : y ∈ region L []) :
    y ∈ projection f x [] := by
  have ext : ∀ v, y ∈ region L v → ∃ i : ℕ, y ∈ region L (v ++ [i]) := by
    intro v hv
    exact mem_iUnion.mp ((hy v).resolve_left (fun h => interior_subset h hv))
  let digit (v : Word) := if h : y ∈ region L v then Classical.choose (ext v h) else 0
  have hd (v : Word) (hv : y ∈ region L v) : y ∈ region L (v ++ [digit v]) := by
    simp only [digit,dite_eq_left hv]
    exact Classical.choose_spec (ext v hv)
  let nodes : ℕ → Word := Nat.rec [] (fun _ v => v ++ [digit v])
  let z : B := fun n => digit (nodes n)
  have hnode (n : ℕ) : pref z n = nodes n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pref,List.range_succ,List.map_append,List.map_singleton]
      exact congrArg (· ++ [z n]) ih
  have hv (n : ℕ) : y ∈ region L (nodes n) := by
    induction n with
    | zero => exact hr
    | succ n ih => exact hd _ ih
  apply (projection_nil f x y).mpr
  refine ⟨z,fun n => ?_⟩
  have hw : y ∈ region L (pref z n) := (hnode n).symm ▸ hv n
  obtain ⟨u,hu,hb⟩ := (region_iff L).mp hw
  obtain ⟨hle,htest⟩ := (hL u _ hu).1
  rw [read x hb hle,pref_len] at htest
  exact htest

theorem chunk {u : Word} (hu : L u []) :
    IsMeagre (box u \ projection f x []) := by
  have hm := residual_of_dense_Gδ (IsGδ.iInter_of_isOpen (step_open L))
    (dense_iInter_of_isOpen (step_open L) (step_dense f x L hL))
  apply Filter.mem_of_superset hm
  intro y hy h
  exact h.2 (realize f x L hL (mem_iInter.mp hy) ((region_iff L).mpr ⟨u,hu,h.1⟩))

omit hL in
theorem nonmeagre_iff :
    ¬ IsMeagre (projection f x []) ↔ ∃ R, Valid f x R ∧ ∃ u, R u [] := by
  constructor
  · exact fun h => ⟨large f x,valid_large f x,large_some f x h⟩
  · rintro ⟨R,hR,u,hu⟩ h
    apply not_isMeagre_of_isOpen (box_open u) (box_nonempty u)
    apply ((chunk f x R hR hu).union h).mono
    intro z hz
    by_cases hp : z ∈ projection f x []
    · exact Or.inr hp
    · exact Or.inl ⟨hz,hp⟩

omit hL in
theorem comeagre_iff :
    IsMeagre (projection f x [])ᶜ ↔ ∃ R, Valid f x R ∧ R [] [] := by
  constructor
  · exact fun h => ⟨large f x,valid_large f x,large_empty f x h⟩
  · rintro ⟨R,hR,h⟩
    apply (chunk f x R hR h).mono
    intro z hz
    exact ⟨by simp [box_empty],hz⟩

end IU924Types.Category
end
#print axioms IU924Types.Category.nonmeagre_iff
#print axioms IU924Types.Category.comeagre_iff

end IU924CategoryTreePart

section IU924CategoryPart

/-!
Compile the category certificates to the effective pointclasses of §9.2.
Even entries of the input code contain the parameter. Odd entries label
pairs of words. All checks on a label use discrete quantifiers and a
computably bounded prefix test.
-/

namespace IU924Types
open Set

namespace Category
open Encodable
open scoped Classical

abbrev Row := Word × Word

def labels (r : B) : Label := fun u v => r (encode (u,v)) = 1

theorem labels_onto (L : Label) : ∃ r, labels r = L := by
  let dec (n : ℕ) := (decode (α := Row) n).getD ([],[])
  refine ⟨fun n => if L (dec n).1 (dec n).2 then 1 else 0,?_⟩
  funext u v
  simp [labels,dec]

private theorem label_ed :
    ED (fun p : Row => fun z => labels (pair z).2 p.1 p.2) := by
  have he : Primrec (fun p : Row => 2 * encode p + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .encode) (.const 1)
  exact ED.atEq he.to_comp (.const 1)

private def evenPart (n : ℕ) (w : Word) : Word :=
  (List.range n).map fun i => w.getD (2*i) 0

private theorem evenPart_pref (n : ℕ) (z : B) :
    evenPart n (pref z (2*n)) = pref (pair z).1 n := by
  apply List.map_congr_left
  intro i hi
  exact get_pref z (Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hi) (by decide : 0 < 2))

variable (f : Test) (hf : Computable f)
include hf in
private theorem fits_ed :
    ED (fun p : Row => fun z => Fits f (pair z).1 p.1 p.2) := by
  have hle : ED (fun p : Row => fun _ => p.2.length ≤ p.1.length) :=
    ED.of_primrec (Primrec.nat_le.comp (Primrec.list_length.comp .snd)
      (Primrec.list_length.comp .fst))
  let read (p : Row × Word) := f
    (interleave (evenPart p.1.2.length p.2) (p.1.1.take p.1.2.length) p.1.2.length,p.1.2)
  have hr : Computable read := by
    have hv : Primrec (fun p : Row × Word => p.1.2) := Primrec.snd.comp .fst
    have hn := Primrec.list_length.comp hv
    have hev : Primrec (fun p : Row × Word => evenPart p.1.2.length p.2) :=
      Primrec.list_map (Primrec.list_range.comp hn)
        (((Primrec.list_getD 0).comp (Primrec.snd.comp .fst)
          (Primrec.nat_mul.comp (.const 2) .snd)).to₂)
    have ht := Primrec.list_take.comp hn (Primrec.fst.comp .fst)
    exact hf.comp ((interleave_comp hev ht hn).pair hv).to_comp
  have hlen : Primrec (fun p : Row => 2*p.2.length) :=
    Primrec.nat_mul.comp (.const 2) (Primrec.list_length.comp .snd)
  refine (hle.and (ED.prefixTest hlen.to_comp hr)).of_iff fun p z => ?_
  simp only [read,evenPart_pref,Fits]

private theorem extension_ed :
    ED (fun p : Row => fun z => ∀ d : Word, ∃ (i : ℕ) (e : Word),
      labels (pair z).2 (p.1 ++ d ++ e) (p.2 ++ [i])) := by
  let g (p : ((Row × Word) × ℕ) × Word) :=
    (p.1.1.1.1 ++ p.1.1.2 ++ p.2, p.1.1.1.2 ++ [p.1.2])
  have hg : Primrec g := by
    have hi : Primrec (fun p : ((Row × Word) × ℕ) × Word => p.1.2) := Primrec.snd.comp .fst
    have hr : Primrec (fun p : ((Row × Word) × ℕ) × Word => p.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp .fst)
    exact (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.fst.comp hr) (Primrec.snd.comp (Primrec.fst.comp .fst)))
      .snd).pair (Primrec.list_append.comp (Primrec.snd.comp hr) (Primrec.list_cons.comp hi (.const [])))
  exact (label_ed.pull hg.to_comp).ex'.ex.all'

include hf in
theorem valid_ed :
    ED (fun _ : Unit => fun z => Valid f (pair z).1 (labels (pair z).2)) := by
  have h := label_ed.neg.or ((fits_ed f hf).and extension_ed)
  have h' := (h.pull (Computable.snd (α := Unit))).all'
  refine h'.of_iff fun _ z => ?_
  simp only [Valid,Prod.forall,imp_iff_not_or]

private theorem root_some_ed :
    ED (fun _ : Unit => fun z => ∃ u, labels (pair z).2 u []) := by
  have hg : Computable (fun p : Unit × Word => (p.2,([] : Word))) := Computable.snd.pair (.const [])
  exact (label_ed.pull hg).ex'

private theorem root_empty_ed :
    ED (fun _ : Unit => fun z => labels (pair z).2 [] []) :=
  label_ed.pull (Computable.const ([],[]))

include hf in
theorem nonmeagre_sigma : Sigma {x : B | ¬ IsMeagre (projection f x [])} := by
  have hall := ((valid_ed f hf).and root_some_ed).1.existsReal
  refine ES.toSigma (P := fun _ : Unit => fun x => ¬ IsMeagre (projection f x []))
    (hall.of_iff ?_) ()
  intro _ x
  simp only [pair_join,nonmeagre_iff]
  constructor
  · exact fun ⟨r,h⟩ => ⟨labels r,h⟩
  · rintro ⟨L,h⟩
    obtain ⟨r,rfl⟩ := labels_onto L
    exact ⟨r,h⟩

include hf in
theorem comeagre_sigma : Sigma {x : B | IsMeagre (projection f x [])ᶜ} := by
  have hall := ((valid_ed f hf).and root_empty_ed).1.existsReal
  refine ES.toSigma (P := fun _ : Unit => fun x => IsMeagre (projection f x [])ᶜ)
    (hall.of_iff ?_) ()
  intro _ x
  simp only [pair_join,comeagre_iff]
  constructor
  · exact fun ⟨r,h⟩ => ⟨labels r,h⟩
  · rintro ⟨L,h⟩
    obtain ⟨r,rfl⟩ := labels_onto L
    exact ⟨r,h⟩

theorem sections {P : B → Set B} (h : Sigma {w | (pair w).2 ∈ P (pair w).1}) :
    ∃ g : Test, Computable g ∧ ∀ x, P x = projection g x [] := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g,hg,fun x => ?_⟩
  ext y
  rw [projection_nil]
  simpa only [mem_ofPred_eq,pair_join] using he (join x y)

end Category

/-- Effective nonmeagerness of the sections of a lightface Δ¹₁ relation. -/
theorem category_test {P : B → Set B} (h : DP P) : Delta {x | ¬ IsMeagre (P x)} := by
  obtain ⟨f,hf,he⟩ := Category.sections h.1
  obtain ⟨g,hg,he'⟩ := Category.sections (P := fun x => (P x)ᶜ) h.2
  constructor
  · simpa only [he] using Category.nonmeagre_sigma f hf
  · have eq : {x | ¬ IsMeagre (P x)}ᶜ = {x | IsMeagre (Category.projection g x [])ᶜ} := by
      ext x
      simp [← he']
    rw [eq]
    exact Category.comeagre_sigma g hg

end IU924Types

#print axioms IU924Types.Category.nonmeagre_sigma
#print axioms IU924Types.Category.comeagre_sigma
#print axioms IU924Types.category_test

end IU924CategoryPart

section IU924SelectorsPart

/-!
The last paragraph of §9.2.4. Start with the three single-test selection
properties. The two effective tests split the inputs into three pieces.
Applying the compact case to a binary indicator shows that pasting along
either split preserves constancy on N.
-/
namespace IU924Types
open Set MeasureTheory
open scoped Classical

variable {N D C : Set B} {P Q : B → Set B}

theorem DP.byCases (hD : Delta D) (hP : DP P) (hQ : DP Q) :
    DP (fun x => if x ∈ D then P x else Q x) := by
  unfold DP at *
  convert (hD.fst.inter hP).union (hD.compl.fst.inter hQ) using 1
  ext x
  by_cases hx : (pair x).1 ∈ D <;> simp [hx]

theorem DB.byCases {s t : B → B} (hD : Delta D)
    (hs : DB (fun x y => s x = y)) (ht : DB (fun x y => t x = y)) :
    DB (fun x y => (if x ∈ D then s x else t x) = y) := by
  unfold DB at *
  convert (hD.fst.inter hs).union (hD.compl.fst.inter ht) using 1
  ext x
  by_cases hx : (pair x).1 ∈ D <;> simp [hx]

private theorem singletonDP {s : B → B} (h : DB (fun x y => s x = y)) :
    DP (fun x => {s x}) := by
  unfold DP
  unfold DB at h
  convert h using 1
  ext x
  exact mem_singleton_iff.trans eq_comm

/-- An invariant lightface split cannot separate two points of N. -/
theorem OriginalSelect.constantOn {D : Set B} (hs : OriginalSelect N) (hD : Delta D)
    (hi : ∀ x y, Pull N F x y → (x ∈ D ↔ y ∈ D)) :
    ∀ x ∈ N, ∀ y ∈ N, x ∈ D ↔ y ∈ D := by
  let f (x : B) := if x ∈ D then (fun _ : ℕ => 1) else (fun _ : ℕ => 0)
  have hf : DB (fun x y => f x = y) :=
    DB.byCases (s := fun _ _ => 1) (t := fun _ _ => 0) hD (db_const 1) (db_const 0)
  have hinv (x y : B) (h : Pull N F x y) : ({f x} : Set B) = {f y} := by
    simp only [f,hi x y h]
  have htest : OneTest (fun x => {f x}) :=
    .inr (.inr (fun _ => ⟨singleton_nonempty _,isCompact_singleton.isSigmaCompact⟩))
  obtain ⟨s,_,hsel,_,hc⟩ := hs _ (singletonDP hf) hinv htest
  intro x hx y hy
  have heq : f x = f y := (mem_singleton_iff.mp (hsel x)).symm.trans
    ((hc x hx y hy).trans (mem_singleton_iff.mp (hsel y)))
  have he := congrFun heq 0
  by_cases h₁ : x ∈ D <;> by_cases h₂ : y ∈ D <;> simp [f,h₁,h₂] at he ⊢

private def SelectOn (N : Set B) (P : B → Set B) (D : Set B) : Prop :=
  ∃ s : B → B, DB (fun x y => s x = y) ∧ (∀ x ∈ D, s x ∈ P x) ∧
    (∀ x y, Pull N F x y → s x = s y) ∧ ∀ x ∈ N, ∀ y ∈ N, s x = s y

/-- Extend the input field by fixed qualifying sections away from the piece.
The global selector of that extension selects the original field on D. -/
private theorem extendPiece (hs : OriginalSelect N) (hP : DP P)
    (hi : ∀ x y, Pull N F x y → P x = P y) (hD : Delta D)
    (hd : ∀ x y, Pull N F x y → (x ∈ D ↔ y ∈ D))
    (T : Set B) (ht : DP (fun _ => T))
    (hq : OneTest (fun x => if x ∈ D then P x else T)) : SelectOn N P D := by
  have hv (x y : B) (h : Pull N F x y) :
      (if x ∈ D then P x else T) = (if y ∈ D then P y else T) := by
    simp only [hi x y h,hd x y h]
  obtain ⟨s,hg,hsel,hI,hN⟩ := hs _ (DP.byCases hD hP ht) hv hq
  exact ⟨s,hg,fun x hx => by simpa only [ite_eq_left hx] using hsel x,hI,hN⟩

private theorem pastePieces (hs : OriginalSelect N) (hD : Delta D)
    (hi : ∀ x y, Pull N F x y → (x ∈ D ↔ y ∈ D))
    (hd : SelectOn N P D) (hc : SelectOn N P C) : SelectOn N P (D ∪ C) := by
  obtain ⟨s,hg,hsel,hI,hN⟩ := hd
  obtain ⟨t,ht,htsel,htI,htN⟩ := hc
  refine ⟨fun x => if x ∈ D then s x else t x,DB.byCases hD hg ht,?_,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ D
    · simp only [ite_eq_left h]; exact hsel x h
    · simp only [ite_eq_right h]; exact htsel x (hx.resolve_left h)
  · intro x y h
    simp only [hi x y h,hI x y h,htI x y h]
  · intro x hx y hy
    simp only [hs.constantOn hD hi x hx y hy,hN x hx y hy,htN x hx y hy]

theorem extend_selector {N : Set B} (hs : OriginalSelect N)
    (hp : ∀ (P : B → Set B), DP P → ∀ μ : Law, Uniform (fun _ => μ) →
      Delta {x | 0 < (μ : Measure B) (P x)})
    (hc : ∀ (P : B → Set B), DP P → Delta {x | ¬ IsMeagre (P x)})
    (hm : ∀ μ : ℕ → Law, Uniform μ → ∃ ν : Law, Uniform (fun _ => ν) ∧
      ∀ s : Set B, 0 < (ν : Measure B) s ↔ ∃ n, 0 < (μ n : Measure B) s) :
    Select N (Pull N F) := by
  intro P hP hi hq
  rcases hq with h | h | h | ⟨μ,hu,hcover⟩
  · exact hs P hP hi (.inl h)
  · exact hs P hP hi (.inr (.inl h))
  · exact hs P hP hi (.inr (.inr h))
  obtain ⟨ν,hν,hmix⟩ := hm μ hu
  let A : Set B := {x | 0 < (ν : Measure B) (P x)}
  let D : Set B := {x | ¬ IsMeagre (P x)}
  have hA : Delta A := hp P hP ν hν
  have hD : Delta D := hc P hP
  have ha (x y : B) (h : Pull N F x y) : x ∈ A ↔ y ∈ A := by simp only [A,mem_ofPred_eq,hi x y h]
  have hd (x y : B) (h : Pull N F x y) : x ∈ D ↔ y ∈ D := by simp only [D,mem_ofPred_eq,hi x y h]
  have hU : DP (fun _ => univ) := delta_univ
  have hpos : SelectOn N P A := by
    refine extendPiece hs hP hi hA ha univ hU (.inl ⟨ν,hν,?_⟩)
    intro x
    dsimp only
    split
    · exact ‹x ∈ A›
    · simp
  have hcat : SelectOn N P D := by
    refine extendPiece hs hP hi hD hd univ hU (.inr (.inl ?_))
    intro x
    dsimp only
    split
    · exact ‹x ∈ D›
    · exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  have hrest : SelectOn N P (A ∪ D)ᶜ := by
    refine extendPiece hs hP hi (hA.union hD).compl ?_ {(fun _ => 0)}
      (singletonDP (s := fun _ _ => 0) (db_const 0)) (.inr (.inr ?_))
    · intro x y h
      simp only [mem_compl_iff,mem_union,ha x y h,hd x y h]
    · intro x
      dsimp only
      split
      · rename_i hx
        rcases hcover x with h | h | h
        · exact (hx (.inl ((hmix _).mpr h))).elim
        · exact (hx (.inr h)).elim
        · exact h
      · exact ⟨singleton_nonempty _,isCompact_singleton.isSigmaCompact⟩
  obtain ⟨s,hg,hsel,hI,hN⟩ := pastePieces hs hA ha hpos (pastePieces hs hD hd hcat hrest)
  refine ⟨s,hg,fun x => hsel x ?_,hI,hN⟩
  by_cases h : x ∈ A ∪ D
  · exact h.elim Or.inl (fun hx => .inr (.inl hx))
  · exact .inr (.inr h)

end IU924Types
#print axioms IU924Types.OriginalSelect.constantOn
#print axioms IU924Types.extend_selector

end IU924SelectorsPart

section IU924ReceiverPart

/-! Corollary 9.2.4. The two carrier sets C and N are inputs from the fixed
example of Theorem 9.2.2. This file does not choose a replacement domain. -/

open InvariantsUniversality InvariantsUniversality.PrimeExtension
open MeasureTheory Function Set

namespace IU924Types

/-- Reindex the actual sequence of binary rows by the recursive natural pairing. -/
def rowPresentation : W ≃ₜ (ℕ → ℕ → Bool) where
  toFun x i j := x (Nat.pair i j)
  invFun x n := x n.unpair.1 n.unpair.2
  left_inv x := by funext i; simp
  right_inv x := by funext i j; simp
  continuous_toFun := continuous_pi fun i => continuous_pi fun j => continuous_apply _
  continuous_invFun := continuous_pi fun n => (continuous_apply n.unpair.2).comp (continuous_apply _)

theorem printed_rows (x y : W) :
    F x y ↔ {i | {j | rowPresentation x i j ≠ rowPresentation y i j}.Infinite}.Finite := Iff.rfl

theorem printed_columns (x y : W) (i j : ℕ) :
    (i,j) ∈ changedColumns x y ↔
      ∃ k, rowPresentation x i (Nat.pair j k) ≠ rowPresentation y i (Nat.pair j k) :=
  mem_changedColumns x y i j

/-- Every new effective operation in the mixed case has been discharged. -/
theorem mixed {N : Set B} (hs : OriginalSelect N) : Select N (Pull N F) :=
  extend_selector hs (fun _ hp _ hμ => probability_test hp hμ)
    (fun _ hp => category_test hp)
    (fun μ hu => ⟨mix μ,mix_uniform hu,mix_pos μ⟩)

/-- Only the original relation needs a selector. Outside N both relations are
the diagonal, while on N the selected value is constant. -/
theorem coarser {N : Set B} {R : W → W → Prop}
    (hs : Select N (Pull N F)) (hr : ∀ x y, F x y → R x y) :
    Select N (Pull N R) := by
  intro P hp hi hq
  have hi' (x y) (h : Pull N F x y) : P x = P y := by
    apply hi
    exact h.imp id fun h => ⟨h.1,h.2.1,hr _ _ h.2.2⟩
  obtain ⟨s,hg,hm,_,hn⟩ := hs P hp hi' hq
  refine ⟨s,hg,hm,?_,hn⟩
  rintro x y (rfl|⟨hx,hy,_⟩)
  · rfl
  · exact hn x hx y hy

/-- Minimal inputs used from the original example. In particular no selector for
a coarsening or for a varying section test appears among the hypotheses. -/
theorem of_presentation {C : Set W} {N : Set B} (hC : HasCube C)
    (hN : Presents C N) (hs : OriginalSelect N) : Result N := by
  obtain ⟨e,he,ie,me,ce,fe,de⟩ := degree_copy hC hN
  have sel := mixed hs
  refine ⟨pull_equivalence f_equiv N,dw_F.pull hN.1,sel,nonsmooth_of_copy me fe,
    proj_continuous.measurable.comp measurable_subtype_coe,
    ⟨e,he,ie,me,ce,fe,de⟩,?_⟩
  intro R hr mr hf
  exact ⟨pull_equivalence hr N,pull_borel hN.2.1 mr,fun hd => hd.pull hN.1,coarser sel hf⟩

/-- The fixed-example receiver. Its argument is the named upstream boundary. -/
theorem degree_of_example {C : Set W} {N : Set B} (h : Example922 C N) : Result N :=
  of_presentation h.cube h.closed h.uniform

end IU924Types

#print axioms IU924Types.degree_copy
#print axioms IU924Types.category_test
#print axioms IU924Types.probability_test
#print axioms IU924Types.mix_uniform
#print axioms IU924Types.mixed
#print axioms IU924Types.coarser
#print axioms IU924Types.of_presentation
#print axioms IU924Types.degree_of_example

end IU924ReceiverPart
