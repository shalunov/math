import IU254PairTransfer

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

universe v

variable {L : Type v} [Countable L] {Y ι : Type*} {n : ℕ}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (s : SlotIndex L) {J : CellBase L → Set (Set Y)}
    {W : Set ((CellBase L × Y) × Witness)} {cols : Reduced s → ι → CellBase L}
    {S : Fin n → Finset ι} {U : Fin n → Set Y} {p : Fin n → ι → Word}
    {a : Ordinal.{0}}

/-- Joint Borelness of the simultaneous pair-success relation on the
actual reduced base and the two independently varied shifts. -/
theorem measurableSet_pairSuccess (hB : BorelPositivity.{v} J) {A : Set (Reduced s)}
    (hA : IsOpen A) (W : Set ((CellBase L × Y) × Witness))
    (S : Fin n → Finset ι) (p : Fin n → ι → Word)
    (hcols : ∀ i, Continuous (fun d => cols d i)) (hU : ∀ j, IsOpen (U j))
    (ha : (Iio a).Countable) : MeasurableSet (pairSuccess s J A W cols S U p a) := by
  let left (q : Reduced s × Shift × Shift) := tailAction s q.1 q.2.1
  let right (q : Reduced s × Shift × Shift) := tailAction s q.1 q.2.2
  have hl : Measurable left :=
    (continuous_tailAction s).measurable.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hr : Measurable right :=
    (continuous_tailAction s).measurable.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let c (q : Reduced s × Shift × Shift) (i : ι × Bool) := cols (if i.2 then right q else left q) i.1
  have hc (i : ι × Bool) : Measurable (fun q => c q i) := by
    rcases i with ⟨i,b⟩
    cases b
    · exact (hcols i).measurable.comp hl
    · exact (hcols i).measurable.comp hr
  have e : pairSuccess s J A W cols S U p a =
      Prod.fst ⁻¹' A ∩ patchTest J (fun q => q.1.1) W c (doubleRoster S)
        U (doublePrefixes p) a := by
    ext q
    have he (j : Fin n) : patch W c (doubleRoster S) U (doublePrefixes p) a j q =
        patch W cols S U p a j (left q) ∩ patch W cols S U p a j (right q) :=
      patch_double W cols S U p a j (left q) (right q)
    simp only [pairSuccess,mem_ofPred_eq,mem_inter_iff,mem_preimage,patchTest,he]
    rfl
  rw [e]
  exact (hA.measurableSet.preimage measurable_fst).inter
    (measurableSet_patchTest hB (measurable_fst.comp measurable_fst) W (doubleRoster S)
      (doublePrefixes p) hc (fun j => (hU j).measurableSet) a ha)

/-- The exact residual pair coloring forced by a meager section.
The final conjunct rules out a homogeneous Cantor family of individually
positive shifts. No perfect set selection is assumed here. -/
theorem meagre_section_obstruction (hJ : SigmaIdealField J) (hB : BorelPositivity.{0} J)
    (hcols : ∀ i, Continuous (fun d => cols d i)) (hU : ∀ j, IsOpen (U j))
    (ha : (Iio a).Countable) {A : Set (Reduced s)} {d : Reduced s}
    (hd : d ∈ A) (hccc : BorelCCC J d.1)
    (hind : ∀ᶠ t in residual Shift, ∀ j, patch W cols S U p a j (tailAction s d t) ∉ J d.1)
    (hmeagre : IsMeagre {q : Shift × Shift | (d,q) ∈ pairSuccess s J A W cols S U p a}) :
    let color := firstFailure J d.1 W cols S U p a (tailAction s d)
    let good (t : Shift) := ∀ j, patch W cols S U p a j (tailAction s d t) ∉ J d.1
    (∀ j, MeasurableSet (color j) ∧ ∀ t u, (t,u) ∈ color j ↔ (u,t) ∈ color j) ∧
      (∀ᶠ q in residual (Shift × Shift), good q.1 ∧ good q.2 ∧ ∃! j, q ∈ color j) ∧
      ∀ f : Shift → Shift, (∀ t, good (f t)) →
        ¬ ∃ j, ∀ t u, t ≠ u → (f t,f u) ∈ color j := by
  have hg : Measurable (tailAction s d) :=
    ((continuous_tailAction s).comp (continuous_const.prodMk continuous_id)).measurable
  have hmc := fun i => (hcols i).measurable
  have hmu := fun j => (hU j).measurableSet
  refine ⟨fun j => ⟨measurableSet_firstFailure hB d.1 W S p hmc hmu a ha hg j,
    firstFailure_symm j⟩,residual_colored_failures hind ?_,
    fun f hf => no_homogeneous_failure hJ hccc hmc hmu ha f hf⟩
  apply hmeagre.mono
  exact fun _ h => ⟨hd,h⟩

#print axioms measurableSet_pairSuccess
#print axioms meagre_section_obstruction

end InvariantsUniversality.LeastSupports.IdealField
