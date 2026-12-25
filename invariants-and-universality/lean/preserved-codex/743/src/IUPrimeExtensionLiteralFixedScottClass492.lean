import IUPrimeExtensionLiteralStablePairIso492

open Set Function MeasureTheory Ordinal Order
open scoped Classical

namespace InvariantsUniversality.PrimeExtension

/-- Single-tape Scott stabilization: the countable bank is over the actual
pairs of tuples in one fixed structure, not a family of structure diagrams. -/
theorem structureTupleStable_self_some_rank (M : StructureTape) :
    ∃ a : CountableRank, structureTupleStable a M M := by
  let value (t : TuplePair) (a : CountableRank) : ℝ :=
    if backForth a.val M t.2.1 M t.2.2 then 1 else 0
  have anti (t : TuplePair) : Antitone (value t) := by
    intro a b hab
    by_cases hb : backForth b.val M t.2.1 M t.2.2
    · have ha : backForth a.val M t.2.1 M t.2.2 := backForth_mono hb hab
      simp only [value, ite_eq_left ha, ite_eq_left hb, le_rfl]
    · by_cases ha : backForth a.val M t.2.1 M t.2.2
      · simp only [value, ite_eq_left ha, ite_eq_right hb, zero_le_one]
      · simp only [value, ite_eq_right ha, ite_eq_right hb, le_rfl]
  obtain ⟨a,h⟩ := real_bank_has_countable_stable_step value anti
  refine ⟨a,?_⟩
  intro k u v hu
  have hv := h ⟨k,u,v⟩
  change (if backForth a.val M u M v then (1 : ℝ) else 0) =
    (if backForth (Order.succ a.val) M u M v then (1 : ℝ) else 0) at hv
  by_contra hn
  rw [ite_eq_left hu, ite_eq_right hn] at hv
  exact one_ne_zero hv

theorem structureTupleStable_of_iso_right {a : CountableRank} {M N : StructureTape}
    (h : structureTupleStable a M M) (e : ℕ ≃ ℕ)
    (he : ∀ n i (u : NatTuple n), M ⟨n,i,u⟩ = N ⟨n,i,e ∘ u⟩) :
    structureTupleStable a M N := by
  intro k u v huv
  have hInv (i j : ℕ) (w : NatTuple i) : N ⟨i,j,w⟩ = M ⟨i,j,e.symm ∘ w⟩ := by
    have hw : e ∘ (e.symm ∘ w) = w := by funext p; exact e.apply_symm_apply (w p)
    simpa only [hw] using (he i j (e.symm ∘ w)).symm
  have hm : backForth a.val M u M (e.symm ∘ v) :=
    backForth_trans a.val huv (backForth_iso a.val e.symm hInv v)
  have hms := h k u (e.symm ∘ v) hm
  have ht := backForth_trans (Order.succ a.val) hms
    (backForth_iso (Order.succ a.val) e he (e.symm ∘ v))
  have hv : e ∘ (e.symm ∘ v) = v := by funext i; exact e.apply_symm_apply (v i)
  simpa only [hv] using ht

private theorem measurable_structureTupleStable_pair (a : CountableRank) :
    Measurable (fun p : StructureTape × StructureTape => structureTupleStable a p.1 p.2) := by
  apply Measurable.forall
  intro k
  apply Measurable.forall
  intro u
  apply Measurable.forall
  intro v
  exact (measurableSet_setOfPred.1 (backForth_borel a.val a.property u v)).imp
    (measurableSet_setOfPred.1
      (backForth_borel (nextCountableRank a).val (nextCountableRank a).property u v))

/-- The isomorphism class of a single countable structure is Borel. This
makes no assertion that the entire structure isomorphism graph is Borel. -/
theorem structureIso_rightClass_borel (M : StructureTape) :
    MeasurableSet {N | structureIso M N} := by
  obtain ⟨a,ha⟩ := structureTupleStable_self_some_rank M
  let zero : NatTuple 0 := Fin.elim0
  have hzero (e : ℕ ≃ ℕ) : e ∘ zero = zero := funext (fun i => Fin.elim0 i)
  have eq : {N | structureIso M N} =
      {N | backForth a.val M zero N zero ∧ structureTupleStable a M N} := by
    ext N
    change structureIso M N ↔ backForth a.val M zero N zero ∧ structureTupleStable a M N
    constructor
    · rintro ⟨e,he⟩
      exact ⟨by simpa only [hzero e] using backForth_iso a.val e he zero,
        structureTupleStable_of_iso_right ha e he⟩
    · rintro ⟨h₁,h₂⟩
      exact structureIso_of_stable_emptyBackForth h₂ h₁
  rw [eq]
  have hp : Measurable (fun N : StructureTape => (M,N)) :=
    measurable_const.prodMk measurable_id
  exact ((backForth_borel a.val a.property zero zero).preimage hp).inter
    ((measurable_structureTupleStable_pair a).setOf.preimage hp)

/-- Pulls back one actual Scott class; it does not need a Borel target
equivalence graph. -/
theorem structureClass_borel_from_native_classification {Y : Type*} [MeasurableSpace Y]
    {R : Y → Y → Prop} {g : Y → StructureTape} (hg : Measurable g)
    (h : ∀ x y, R x y ↔ structureIso (g x) (g y)) (y : Y) :
    MeasurableSet {x | R x y} := by
  have eq : {x | R x y} = g ⁻¹' {M | structureIso (g y) M} := by
    ext x
    change R x y ↔ structureIso (g y) (g x)
    exact (h x y).trans ⟨structureIso_equivalence.symm,structureIso_equivalence.symm⟩
  rw [eq]
  exact (structureIso_rightClass_borel (g y)).preimage hg

/-- For a Borel reduction to a Borel graph (the predecessor/potential-rank
branches), a class is only one fixed section of that graph. -/
theorem class_borel_from_borel_graph_reduction {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] {R : Y → Y → Prop} {T : Z → Z → Prop}
    {g : Y → Z} (hg : Measurable g) (hT : MeasurableSet {p : Z × Z | T p.1 p.2})
    (h : ∀ x y, R x y ↔ T (g x) (g y)) (y : Y) : MeasurableSet {x | R x y} := by
  have eq : {x | R x y} = (fun x => (g x,g y)) ⁻¹' {p : Z × Z | T p.1 p.2} := by
    ext x
    exact h x y
  rw [eq]
  exact hT.preimage (hg.prodMk measurable_const)

#print axioms structureIso_rightClass_borel
#print axioms structureClass_borel_from_native_classification

end InvariantsUniversality.PrimeExtension
