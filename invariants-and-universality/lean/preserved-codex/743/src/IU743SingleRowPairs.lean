import IU743RelativeTupleCodes
import IU743HaarRowList
import IU743CategoryRowList
import IU743OneRelativeComparison

/-! The bounded layers in the single-row theorem, specialized to the
pointwise symmetries of the prime composition. There is one depth for
the two readings. Representatives of typical classes can differ. -/

open Set Function Filter MeasureTheory MeasureTheory.Measure Ordinal Topology
open scoped Classical Topology

namespace InvariantsUniversality.PrimeExtension

noncomputable section

variable {F : Cantor → StructureTape} (m : Measurable F)
    (hs : ∀ n x y, structureIso (F x) (F (rawRowSplice (boolCode {n}) y x)))
    (hr : ∀ x y, (∀ n, (rowTouches (bitsDiff x y) n).Finite) → structureIso (F x) (F y))

include m hs hr

/-- Simultaneously at every arity, the sets of realized tuple types at
this depth are constant on a typical set. The filter selects either of
the two original readings of typicality. -/
theorem single_row_tuple_layer (l : Filter Cantor) [CountableInterFilter l]
    (hl : l = ae JPCube.fairHaar ∨ l = residual Cantor) (a : CountableRank) :
    ∃ z, ∀ᶠ x in l, tupleTypesIncluded a.val (F x) (F z) ∧
      tupleTypesIncluded a.val (F z) (F x) := by
  have get {p : Cantor → Prop} (h : ∀ᶠ x in l, p x) : ∃ x, p x := by
    rcases hl with rfl|rfl
    · exact h.exists
    · exact (dense_of_mem_residual h).nonempty
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let : Countable (Iio a.val) :=
      (Cardinal.countable_Iio_of_lt_omega_one a.property).to_subtype
    choose t ht using fun b : Iio a.val =>
      ih ⟨b.val,show b.val < (ω₁ : Ordinal.{0}) from lt_trans (show b.val < a.val from b.property) a.property⟩ b.property
    have hPrev := eventually_countable_forall.mpr ht
    obtain ⟨r,hr₀⟩ := get hPrev
    have lower : ∀ᶠ x in l, ∀ b : Iio a.val, tupleTypesIncluded b.val (F x) (F r) :=
      hPrev.mono fun _ hx b => (hx b).1.trans (hr₀ b).2
    choose g mg inv read using relative_tuple_list a (F r)
    have per (k : ℕ) : ∃ z, ∀ᶠ x in l,
        range (fun i => g k i (F x)) = range (fun i => g k i (F z)) := by
      let c (i : ℕ) := g k i ∘ F
      have mc (i : ℕ) : Measurable (c i) := (mg k i).comp m
      have cr (x y : Cantor) (h : ∀ n, (rowTouches (bitsDiff x y) n).Finite) :
          range (fun i => c i x) = range (fun i => c i y) := inv k _ _ (hr x y h)
      have cs (n : ℕ) (x y : Cantor) : range (fun i => c i x) =
          range (fun i => c i (rawRowSplice (boolCode {n}) y x)) := inv k _ _ (hs n x y)
      rcases hl with rfl|rfl
      · exact haar_row_list_erasure c mc cr cs
      · exact category_row_list_erasure c mc cr cs
    choose z hz using per
    have common := lower.and (eventually_countable_forall.mpr hz)
    obtain ⟨s,hs₀⟩ := get common
    refine ⟨s, common.mono fun x hx => ⟨?_,?_⟩⟩
    · exact fun k => read k _ _ hx.1 hs₀.1 ((hx.2 k).trans (hs₀.2 k).symm)
    · exact fun k => read k _ _ hs₀.1 hx.1 ((hs₀.2 k).trans (hx.2 k).symm)

/-- The two missing pair statements hold for every one fixed countable
depth, on the original independent pair space. -/
theorem single_row_bounded_pair_agreement (a : CountableRank) :
    StructureRankZeroPair F a ∈ ae fairPair ∧
    StructureRankZeroPair F a ∈ residual CantorPair := by
  have single (l : Filter Cantor) [CountableInterFilter l]
      (hl : l = ae JPCube.fairHaar ∨ l = residual Cantor) :
      ∀ᶠ x in l, ∀ᶠ y in l, (x,y) ∈ StructureRankZeroPair F a := by
    obtain ⟨z,hz⟩ := single_row_tuple_layer m hs hr l hl a
    refine hz.mono fun x hx => hz.mono fun y hy => ?_
    obtain ⟨v,hv⟩ := (hx.1.trans hy.2) 0 Fin.elim0
    have eq : v = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [eq] at hv
    exact hv
  have mb := structureRankZeroPair_borel m a
  exact ⟨(ae_prod_iff_ae_ae mb).mpr (single _ (.inl rfl)),
    (comeager_pair_iff_sections mb).mpr (single _ (.inr rfl))⟩

/-- Use one fixed relative comparison for the two independent inputs.
The Borel comparison event witnesses both readings without taking the
isomorphism graph itself as a Borel event. -/
theorem single_row_one_fixed_comparison :
    ∃ a : CountableRank, ∃ S : Set CantorPair, MeasurableSet S ∧
      S ∈ ae fairPair ∧ S ∈ residual CantorPair ∧
      S ⊆ StructureRankZeroPair F a ∧ ∀ p ∈ S, structureIso (F p.1) (F p.2) := by
  obtain ⟨a,S,mS,hμ,hc,h⟩ := one_relative_comparison (m.comp measurable_fst) (m.comp measurable_snd)
  obtain ⟨pμ,pc⟩ := single_row_bounded_pair_agreement m hs hr a
  exact ⟨a,S ∩ StructureRankZeroPair F a,mS.inter (structureRankZeroPair_borel m a),
    inter_mem hμ pμ,inter_mem hc pc,inter_subset_right,
    fun p hp => (h p hp.1 a le_rfl).mp hp.2⟩

end

#print axioms single_row_tuple_layer
#print axioms single_row_bounded_pair_agreement
#print axioms single_row_one_fixed_comparison
end InvariantsUniversality.PrimeExtension
