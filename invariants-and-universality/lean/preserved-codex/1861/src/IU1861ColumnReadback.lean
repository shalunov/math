import IU1861MixedIndices

/-! The last two coordinate changes in return.tex 851–860.
The category step is on the pullback by the chosen Haar map. -/

open Set Function Filter MeasureTheory Topology
open scoped Classical Topology ENNReal

namespace InvariantsUniversality.PrimeExtension
noncomputable section

variable {s : PrimeStageData} {D : Type*} [Countable D]

theorem MixedField.horizontal (Q : MixedField s) (y : FieldPoint) :
    MeasurableSet {x | y ∈ Q.P x} :=
  Q.graph.preimage (measurable_id.prodMk measurable_const)

theorem MixedField.positive_fixed (Q : MixedField s) (h : ∀ x, Q.piece x = 0) :
    ∃ y, ∀ᵐ x ∂JPCube.fairHaar, y ∈ Q.P x := by
  let _ := Q.prob
  exact positive_field_fixed_Haar Q.P Q.graph Q.ν Q.flips fun x => Q.piece_positive (h x)

/-- A fixed nonmeager piece remains nonmeager after actual column
pullback, with the same horizontal sections read on the Haar copy. -/
theorem MixedField.category_fixed_after (Q : MixedField s) (e : ColumnCube s)
    (h : ∀ x, Q.piece x = 1) :
    ∃ y, ∀ᶠ x in residual Cantor, y ∈ Q.P (e.run x) := by
  let R := Q.pull e
  have inv (x z : Cantor) (p : (bitsDiff x z).Finite) : R.P x = R.P z :=
    Q.rows _ _ ((e.rows x z).mpr (finite_diff_rowF p))
  exact nonmeagre_field_fixed_category R.P R.graph inv
    (fun x => Q.piece_nonmeagre (h (e.run x)))

/-- Intersect only the nonmeager pieces, once the Haar cube is known.
Every point of the resulting *whole* category cube passes these tests. -/
theorem mixed_category_cube_after (Q : D → MixedField s)
    (idx : D → Fin 3) (tag : ∀ i x, (Q i).piece x = idx i) (e : ColumnCube s) :
    ∃ (c : ColumnCube s) (y : D → FieldPoint), ∀ i, idx i = 1 →
      ∀ x ∈ JPCube.cube c.a c.F, y i ∈ (Q i).P (e.run x) := by
  have per (i : D) : ∃ y : FieldPoint, ∀ᶠ x in residual Cantor,
      idx i = 1 → y ∈ (Q i).P (e.run x) := by
    by_cases h : idx i = 1
    · obtain ⟨y,hy⟩ := (Q i).category_fixed_after e (fun x => (tag i x).trans h)
      exact ⟨y,hy.mono fun _ hx _ => hx⟩
    · exact ⟨fun _ => 0,Eventually.of_forall fun _ hi => (h hi).elim⟩
  choose y hy using per
  let A := ⋂ i, {x | idx i = 1 → y i ∈ (Q i).P (e.run x)}
  have m : MeasurableSet A := by
    apply MeasurableSet.iInter
    intro i
    by_cases h : idx i = 1
    · simp only [h,true_implies]
      exact ((Q i).pull e).horizontal (y i)
    · simp [h]
  have good : A ∈ residual Cantor := countable_iInter_mem.mpr hy
  obtain ⟨c,hc⟩ := whole_cube_of_comeager s m good
  exact ⟨c,y,fun i hi _ hx => (mem_iInter.mp (hc hx) i) hi⟩

/-- Actual composite maps preserve both comparisons and every changed
column. The input to the category map is the final free tape. -/
theorem four_column_maps (r e h c : ColumnCube s) :
    let g := r.run ∘ e.run ∘ h.run ∘ c.run
    Continuous g ∧ Injective g ∧
    (∀ x y, s.ideal.Rel (g x) (g y) ↔ s.ideal.Rel x y) ∧
    (∀ x y, rowF (g x) (g y) ↔ rowF x y) ∧
    ∀ x y, changedColumns (g x) (g y) = changedColumns x y := by
  refine ⟨r.cont.comp (e.cont.comp (h.cont.comp c.cont)),
    r.inj.comp (e.inj.comp (h.inj.comp c.inj)),?_,?_,?_⟩
  · exact fun x y => (r.rel _ _).trans ((e.rel _ _).trans ((h.rel _ _).trans (c.rel x y)))
  · exact fun x y => (r.rows _ _).trans ((e.rows _ _).trans ((h.rows _ _).trans (c.rows x y)))
  · exact fun x y => (r.cols _ _).trans ((e.cols _ _).trans ((h.cols _ _).trans (c.cols x y)))

end

#print axioms MixedField.horizontal
#print axioms MixedField.positive_fixed
#print axioms MixedField.category_fixed_after
#print axioms mixed_category_cube_after
#print axioms four_column_maps
end InvariantsUniversality.PrimeExtension
