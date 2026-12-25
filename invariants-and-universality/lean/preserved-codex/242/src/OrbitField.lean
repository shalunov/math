import PowerDefs

/-! §2.4.2, lines 974–980. The category quantifier in a varying closed subspace. -/
namespace InvariantsUniversality.ThirdOrbit
open Set Filter Topology TopologicalSpace

universe u v
variable {X : Type u} {Y : Type v}

/-- For relative nonmeagerness of a complement, a smaller relative open must
actually hit the fiber. An ambient basic open can miss the entire fiber. -/
private theorem relative_complement [TopologicalSpace Y]
    {D : Set Y} [BaireSpace D] {B : Set (Set Y)} (hB : IsTopologicalBasis B)
    {Q : Set D} (hQ : BaireMeasurableSet Q) {U : Set Y} (hU : IsOpen U) :
    ¬IsMeagre (Qᶜ ∩ Subtype.val ⁻¹' U) ↔
      ∃ V : B, (D ∩ (V.val ∩ U)).Nonempty ∧ IsMeagre (Q ∩ Subtype.val ⁻¹' (V.val ∩ U)) := by
  constructor
  · intro hn
    obtain ⟨O, ho, he⟩ := (hQ.compl.inter
      (hU.preimage continuous_subtype_val).baireMeasurableSet).residualEq_isOpen
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp ho
    have hne : ((Qᶜ ∩ Subtype.val ⁻¹' U) ∩ Subtype.val ⁻¹' W).Nonempty := by
      by_contra hem
      apply hn
      dsimp [IsMeagre]
      filter_upwards [eventuallyEqSet_iff.mp he] with y hy
      exact fun h => hem ⟨y, h, hy.mp h⟩
    obtain ⟨y, hy, hyW⟩ := hne
    obtain ⟨V, hV, hyV, hVW⟩ := hB.exists_subset_of_mem_open (show y.val ∈ W from hyW) hW
    refine ⟨⟨V, hV⟩, ⟨y.val, y.property, hyV, hy.2⟩, ?_⟩
    dsimp [IsMeagre]
    filter_upwards [eventuallyEqSet_iff.mp he] with z hz
    exact fun h => (hz.mpr (hVW h.2.1)).1 h.1
  · rintro ⟨V, ⟨y, hy, hyVU⟩, hm⟩ hn
    have ho : IsOpen ((Subtype.val : D → Y) ⁻¹' (V.val ∩ U)) :=
      ((hB.isOpen V.property).inter hU).preimage continuous_subtype_val
    apply not_isMeagre_of_isOpen ho ⟨⟨y, hy⟩, hyVU⟩
    apply (hm.union hn).mono
    intro z hz
    by_cases h : z ∈ Q
    · exact Or.inl ⟨h, hz⟩
    · exact Or.inr ⟨h, hz.2⟩

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private def fiberSection (C : X → Set Y) (A : Set (X × Y)) (x : X) : Set (C x) :=
  (fun y : C x => (x, y.val)) ⁻¹' A

private def fiberLarge (C : X → Set Y) (A : Set (X × Y)) (U : Set Y) : Set X :=
  {x | ¬IsMeagre (fiberSection C A x ∩ Subtype.val ⁻¹' U)}

/-- A nonmeagerness test on an arbitrary ambient open, relative to the closed fiber. -/
theorem field_nonmeager {C : X → Set Y} (cl : ∀ x, IsClosed (C x))
    (hit : ∀ U : Set Y, IsOpen U → MeasurableSet {x | (C x ∩ U).Nonempty})
    {A : Set (X × Y)} (m : MeasurableSet A) {U : Set Y} (hU : IsOpen U) :
    MeasurableSet {x | ¬IsMeagre ({y : C x | (x, y.val) ∈ A} ∩ Subtype.val ⁻¹' U)} := by
  change MeasurableSet (fiberLarge C A U)
  obtain ⟨B, hc, _, hB⟩ := exists_countable_basis Y
  let _ : Countable B := hc.to_subtype
  let _ (x : X) : PolishSpace (C x) := (cl x).polishSpace
  revert U
  induction A, m using MeasurableSet.induction_on_open with
  | isOpen A hA =>
    intro U hU
    let W (V : B) := interior {x : X | ∀ y ∈ V.val, (x, y) ∈ A}
    have he : fiberLarge C A U = ⋃ V : B, W V ∩ {x | (C x ∩ (V.val ∩ U)).Nonempty} := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hyU⟩ := nonempty_of_not_isMeagre hx
        obtain ⟨R, S, hR, hS, hxR, hyS, hRS⟩ := isOpen_prod_iff.mp hA x y.val hy
        obtain ⟨V, hV, hyV, hVS⟩ := hB.exists_subset_of_mem_open hyS hS
        refine mem_iUnion.mpr ⟨⟨V, hV⟩, ?_, ⟨y.val, y.property, hyV, hyU⟩⟩
        exact mem_interior.mpr ⟨R, fun _ hz _ hw => hRS ⟨hz, hVS hw⟩, hR, hxR⟩
      · intro hx
        obtain ⟨V, hxW, y, hy, hyV, hyU⟩ := mem_iUnion.mp hx
        have ho : IsOpen (fiberSection C A x) :=
          hA.preimage (continuous_const.prodMk continuous_subtype_val)
        exact not_isMeagre_of_isOpen (ho.inter (hU.preimage continuous_subtype_val))
          ⟨⟨y, hy⟩, interior_subset hxW y hyV, hyU⟩
    rw [he]
    exact MeasurableSet.iUnion fun V => isOpen_interior.measurableSet.inter
      (hit _ ((hB.isOpen V.property).inter hU))
  | compl A mA ih =>
    intro U hU
    have he : fiberLarge C Aᶜ U =
        ⋃ V : B, {x | (C x ∩ (V.val ∩ U)).Nonempty} ∩ (fiberLarge C A (V.val ∩ U))ᶜ := by
      ext x
      have hm : MeasurableSet (fiberSection C A x) :=
        mA.preimage (measurable_const.prodMk measurable_subtype_coe)
      change ¬IsMeagre ((fiberSection C A x)ᶜ ∩ Subtype.val ⁻¹' U) ↔ _
      rw [relative_complement hB hm.baireMeasurableSet hU]
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, fiberLarge, not_not]
    rw [he]
    apply MeasurableSet.iUnion
    intro V
    have hv := (hB.isOpen V.property).inter hU
    exact (hit _ hv).inter (ih hv).compl
  | iUnion A _ _ ih =>
    intro U hU
    have he : fiberLarge C (⋃ n, A n) U = ⋃ n, fiberLarge C (A n) U := by
      ext x
      simp only [fiberLarge, fiberSection, preimage_iUnion, iUnion_inter, mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h
        by_contra! hn
        exact h (isMeagre_iUnion hn)
      · rintro ⟨n, hn⟩ hm
        exact hn (hm.mono (subset_iUnion (fun i => fiberSection C (A i) x ∩ Subtype.val ⁻¹' U) n))
    rw [he]
    exact MeasurableSet.iUnion fun n => ih n hU

/-- Comeagerness in the actual closed fiber is a Borel test in the parameter. -/
theorem field_test {C : X → Set Y} (cl : ∀ x, IsClosed (C x))
    (hit : ∀ U : Set Y, IsOpen U → MeasurableSet {x | (C x ∩ U).Nonempty})
    {A : Set (X × Y)} (m : MeasurableSet A) :
    MeasurableSet {x | ∀ᶠ y : ↥(C x) in residual _, (x,y.val) ∈ A} := by
  apply (field_nonmeager cl hit m.compl isOpen_univ).compl.congr
  ext x
  change ¬¬IsMeagre ((fiberSection C A x)ᶜ ∩ Subtype.val ⁻¹' (univ : Set Y)) ↔ _
  rw [not_not, preimage_univ, inter_univ, IsMeagre, compl_compl]
  rfl

end InvariantsUniversality.ThirdOrbit

