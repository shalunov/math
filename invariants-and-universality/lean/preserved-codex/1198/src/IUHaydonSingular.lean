import IUHaydonLimit
import IUHaydonIndex
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Koszmider and Silber, arXiv:2312.02750, Lemma 8, Corollaries 9
and 12, and the start of Proposition 23. For singular measures, use
compact approximants on opposite carriers. Each pair is separated by
one projection, so countably many such separations suffice. -/

open Set MeasureTheory
open scoped ENNReal

namespace Haydon
noncomputable section

private theorem compact_carrier {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    {E : Set X} (hE : MeasurableSet E) (hfull : μ Eᶜ = 0) :
    ∃ F : ℕ → Set X, (∀ n, F n ⊆ E) ∧ (∀ n, IsCompact (F n)) ∧ μ (⋃ n, F n)ᶜ = 0 := by
  have approx (n : ℕ) :=
    hE.exists_isCompact_sdiff_lt (measure_ne_top μ E)
      (show (n : ℝ≥0∞)⁻¹ ≠ 0 from ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  choose F hsub hco hlt using approx
  refine ⟨F,hsub,hco,?_⟩
  have hnull : μ (E \ ⋃ n, F n) = 0 := by
    by_contra h
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt h
    have sub : (E \ ⋃ n, F n) ⊆ E \ F n :=
      fun _ hx => ⟨hx.1, fun hmem => hx.2 (mem_iUnion.mpr ⟨n,hmem⟩)⟩
    exact hn.not_ge ((measure_mono sub).trans (hlt n).le)
  apply measure_mono_null _ (measure_union_null hnull hfull)
  intro x hx
  exact (em (x ∈ E)).elim (fun h => Or.inl ⟨h,hx⟩) Or.inr

variable {K : Index → Type} [∀ i, TopologicalSpace (K i)]
    (p : ∀ i j : Index, i ≤ j → C(K j, K i))

/-- Agreement at a later coordinate forces agreement at every earlier one. -/
private theorem agree_earlier {i j : Index} (h : i ≤ j) {x y : Limit p}
    (he : proj p j x = proj p j y) : proj p i x = proj p i y :=
  (x.property i j h).symm.trans ((congrArg (p i j h) he).trans (y.property i j h))

variable [∀ i, T2Space (K i)]

/-- The closed subsets of the compact product consisting of pairs
agreeing up to a given stage decrease, with empty intersection. -/
private theorem compact_separation {D F : Set (Limit p)}
    (hD : IsCompact D) (hF : IsCompact F) (h : Disjoint D F) :
    ∃ i, ∀ x ∈ D, ∀ y ∈ F, proj p i x ≠ proj p i y := by
  by_contra! hn
  let S (i : Index) := (D ×ˢ F) ∩
    {z : Limit p × Limit p | proj p i z.1 = proj p i z.2}
  have hc (i : Index) : IsCompact (S i) :=
    (hD.prod hF).inter_right (isClosed_eq ((proj p i).continuous.comp continuous_fst)
      ((proj p i).continuous.comp continuous_snd))
  have hd : Directed (· ⊇ ·) S := by
    have mono {i j} (hij : i ≤ j) : S j ⊆ S i :=
      fun _ hz => ⟨hz.1,agree_earlier p hij hz.2⟩
    exact fun i j => ⟨max i j,mono (le_max_left _ _),mono (le_max_right _ _)⟩
  have hne (i : Index) : (S i).Nonempty := by
    obtain ⟨x,hx,y,hy,he⟩ := hn i
    exact ⟨(x,y),⟨hx,hy⟩,he⟩
  obtain ⟨⟨x,y⟩,hxy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hd hne hc (fun i => (hc i).isClosed)
  have he : x = y := Subtype.ext (funext fun i => (mem_iInter.mp hxy i).2)
  have hx : x ∈ D := (mem_iInter.mp hxy ⊥).1.1
  have hy : y ∈ F := (mem_iInter.mp hxy ⊥).1.2
  exact disjoint_left.mp h hx (he.symm ▸ hy)

variable [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]

local instance singularLimitMeasurable : MeasurableSpace (Limit p) := borel _
local instance singularLimitBorel : BorelSpace (Limit p) := ⟨rfl⟩

/-- The two mutually singular Radon laws are separated by the pullback
of a Borel set from one countable stage. The stage set is a countable
union of compact images of subsets of the ν-carrier. -/
theorem singular_at_stage {ν μ : Measure (Limit p)}
    [IsProbabilityMeasure ν] [ν.Regular] [IsProbabilityMeasure μ] [μ.Regular]
    (hs : ν ⟂ₘ μ) :
    ∃ i, ∃ E : Set (K i), MeasurableSet E ∧
      μ (proj p i ⁻¹' E) = 0 ∧ ν (proj p i ⁻¹' E)ᶜ = 0 := by
  classical
  obtain ⟨D,hD,hμ,hν⟩ := hs.symm
  obtain ⟨F,hFD,hFc,hF⟩ := compact_carrier ν hD hν
  obtain ⟨G,hGD,hGc,hG⟩ := compact_carrier μ hD.compl (by rwa [compl_compl])
  have sep (q : ℕ × ℕ) : ∃ i, ∀ x ∈ F q.1, ∀ y ∈ G q.2, proj p i x ≠ proj p i y :=
    compact_separation p (hFc q.1) (hGc q.2)
      (disjoint_left.mpr fun _ hx hy => hGD q.2 hy (hFD q.1 hx))
  choose stage hstage using sep
  obtain ⟨i,hi⟩ := countable_bounded (range stage) (countable_range stage)
  let E := ⋃ n, proj p i '' F n
  refine ⟨i,E,MeasurableSet.iUnion (fun n =>
    ((hFc n).image (proj p i).continuous).isClosed.measurableSet),?_,?_⟩
  · apply measure_mono_null _ hG
    intro y hy hGy
    obtain ⟨m,hm⟩ := mem_iUnion.mp hGy
    obtain ⟨n,x,hx,he⟩ := mem_iUnion.mp (show proj p i y ∈ E from hy)
    exact hstage (n,m) x hx y hm
      (agree_earlier p (hi _ (mem_range_self (n,m))).le he)
  · apply measure_mono_null _ hF
    intro x hx hFx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hFx
    exact hx (show proj p i x ∈ E from mem_iUnion.mpr ⟨n,x,hn,rfl⟩)

#print axioms compact_carrier
#print axioms agree_earlier
#print axioms compact_separation
#print axioms singular_at_stage
end
end Haydon
