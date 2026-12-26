import IU923Typical
import IU923Support
import IU923Cube

/-! Lemma 9.2.3 (Refinement), effective.tex lines 58–81. -/

open Set MeasureTheory
open InvariantsUniversality.RowPermutation InvariantsUniversality.JPCube

namespace IU923
variable {P : W → Set B}

theorem typical_measure (h : light cp (fun p => p.2 ∈ P p.1))
    (hi : ∀ x z, F x z → P x = P z)
    {ν : Measure B} (hl : law ν) (hp : ∀ x, 0 < ν (P x)) :
    ∃ y ∈ ByMeasure P, hyp y := by
  let : IsProbabilityMeasure ν := hl.1
  exact law_basis hl (light_by_measure h hi) (large_measure ν (field_measurable h) hp)

theorem typical_point (h : light cp (fun p => p.2 ∈ P p.1))
    (hi : ∀ x z, F x z → P x = P z) (hl : Large P) :
    ∃ y, hyp y ∧ (y ∈ ByCategory P ∨ y ∈ ByMeasure P) := by
  rcases hl with ⟨ν, hn, hp⟩ | hc | hk
  · obtain ⟨y,hy,he⟩ := typical_measure h hi hn hp
    exact ⟨y,he,.inr hy⟩
  · obtain ⟨y,hy,he⟩ := typical_category h hi hc
    exact ⟨y,he,.inl hy⟩
  · obtain ⟨y,hy,he⟩ := typical_sigma h hi hk
    exact ⟨y,he,.inl hy⟩

theorem refinement_free : FreeGoal := by
  intro P hi h hl
  obtain ⟨y, hy, ht⟩ := typical_point h hi hl
  let A : Set W := {x | y ∈ P x}
  have hs : LightfaceDelta11 (unflat ⁻¹' A) := by
    apply light.toJPCube
    have e : cw ∘ unflat = (fun x : Cantor => fun n => (x n).toNat) := by
      funext x n
      simp [cw,unflat]
    rw [← e]
    exact (light_section hy h).comp unflat
  obtain ⟨r,hr,he,hm⟩ := physical_cube hs ht
  exact ⟨r,y,hr,hyp_cq_of_hyperarithmetic he,hy,hm⟩

/-- For every hyperarithmetic starting condition and every invariant
lightface field satisfying any of the three hypotheses, find a literal
hyperarithmetic extension and a hyperarithmetic point accepted everywhere
on the extension's entire F-saturation. -/
theorem printed_refinement_9_2_3 : Printed923 :=
  printed_iff_free.mpr refinement_free

end IU923
