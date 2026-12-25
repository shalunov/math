import IU1861ColumnReadback
import IU1861CompactField

/-! The two successive cubes of return.tex 851–860. Countably many
positive and Kσ fields share one Haar cube. The other fields share
one category cube in the resulting coordinates. -/

open Set Function Filter MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.PrimeExtension
noncomputable section

variable {s : PrimeStageData} {D : Type*} [Countable D]

theorem mixed_haar_cube (Q : D → MixedField s)
    (idx : D → Fin 3) (tag : ∀ i x, (Q i).piece x = idx i) :
    ∃ (e : ColumnCube s) (y : D → FieldPoint), ∀ i, idx i ≠ 1 →
      ∀ x ∈ JPCube.cube e.a e.F, y i ∈ (Q i).P x := by
  have per (i : D) : ∃ y : FieldPoint, ∀ᵐ x ∂JPCube.fairHaar,
      idx i ≠ 1 → y ∈ (Q i).P x := by
    by_cases h : idx i = 1
    · exact ⟨fun _ => 0,Eventually.of_forall fun _ hi => (hi h).elim⟩
    have alt : idx i = 0 ∨ idx i = 2 := by omega
    rcases alt with h₀|h₂
    · obtain ⟨y,hy⟩ := (Q i).positive_fixed (fun x => (tag i x).trans h₀)
      exact ⟨y,hy.mono fun _ hx _ => hx⟩
    · obtain ⟨y,hy⟩ := (Q i).compact_fixed (fun x => (tag i x).trans h₂)
      exact ⟨y,hy.mono fun _ hx _ => hx⟩
  choose y hy using per
  let A := ⋂ i, {x | idx i ≠ 1 → y i ∈ (Q i).P x}
  have m : MeasurableSet A := by
    apply MeasurableSet.iInter
    intro i
    by_cases h : idx i = 1
    · simp [h]
    · simp only [ne_eq,h,not_false_eq_true,true_implies]
      exact (Q i).horizontal (y i)
  have good : A ∈ ae JPCube.fairHaar := countable_iInter_mem.mpr hy
  obtain ⟨e,he⟩ := whole_cube_of_conull s m good
  exact ⟨e,y,fun i hi _ hx => (mem_iInter.mp (he hx) i) hi⟩

/-- The final answers work on the original fields at the actual
composite. Both intermediate cubes are retained, with their
respective membership properties on the entire cubes. -/
theorem mixed_two_cubes (r e : ColumnCube s) (Q : D → MixedField s)
    (idx : D → Fin 3) (tag : ∀ i x, (Q i).piece (r.run (e.run x)) = idx i) :
    ∃ (h c : ColumnCube s) (y : D → FieldPoint),
      (∀ i, idx i ≠ 1 → ∀ x ∈ JPCube.cube h.a h.F, y i ∈ (Q i).P (r.run (e.run x))) ∧
      (∀ i, idx i = 1 → ∀ x ∈ JPCube.cube c.a c.F, y i ∈ (Q i).P (r.run (e.run (h.run x)))) ∧
      ∀ i z, y i ∈ (Q i).P (r.run (e.run (h.run (c.run z)))) := by
  let R (i : D) := ((Q i).pull r).pull e
  have piece (i : D) (x : Cantor) : (R i).piece x = idx i := tag i x
  obtain ⟨h,yh,hh⟩ := mixed_haar_cube R idx piece
  obtain ⟨c,yc,hc⟩ := mixed_category_cube_after R idx piece h
  let y (i : D) := if idx i = 1 then yc i else yh i
  have validH (i : D) (hi : idx i ≠ 1) (x : Cantor) (hx : x ∈ JPCube.cube h.a h.F) :
      y i ∈ (R i).P x := by
    rw [show y i = yh i from ite_eq_right hi]
    exact hh i hi x hx
  have validC (i : D) (hi : idx i = 1) (x : Cantor) (hx : x ∈ JPCube.cube c.a c.F) :
      y i ∈ (R i).P (h.run x) := by
    rw [show y i = yc i from ite_eq_left hi]
    exact hc i hi x hx
  refine ⟨h,c,y,validH,validC,?_⟩
  intro i z
  by_cases hi : idx i = 1
  · exact validC i hi _ (c.range_in_cube ⟨z,rfl⟩)
  · exact validH i hi _ (h.range_in_cube ⟨c.run z,rfl⟩)

end
#print axioms mixed_haar_cube
#print axioms mixed_two_cubes
end InvariantsUniversality.PrimeExtension
