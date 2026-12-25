import IU1861SectionTests
import IU1861ColumnCube

/-! return.tex 826–849, effective.tex 245–252. Test positivity first,
then nonmeagerness. Keep the resulting index as a smooth observation. -/

open Set Function Filter MeasureTheory Topology MeasurableSpace
open scoped Classical Topology ENNReal
open InvariantsUniversality.PrimeChain
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement

namespace InvariantsUniversality.PrimeExtension
noncomputable section

abbrev FieldPoint := ℕ → ℕ

/-- Each field has its own single probability law. The alternative
is quantified inside the parameter, independently for every field. -/
structure MixedField (s : PrimeStageData) where
  P : Cantor → Set FieldPoint
  ν : Measure FieldPoint
  prob : IsProbabilityMeasure ν
  graph : MeasurableSet {p : Cantor × FieldPoint | p.2 ∈ P p.1}
  inv : ∀ x y, s.ideal.Rel x y → P x = P y
  sections : ∀ x, ((P x).Nonempty ∧ IsSigmaCompact (P x)) ∨
    ¬ IsMeagre (P x) ∨ 0 < ν (P x)

namespace MixedField
variable {s : PrimeStageData} (Q : MixedField s)

def piece (x : Cantor) : Fin 3 :=
  if 0 < Q.ν (Q.P x) then 0 else if ¬ IsMeagre (Q.P x) then 1 else 2

theorem piece_borel : Measurable Q.piece := by
  let _ := Q.prob
  exact Measurable.ite (section_positive_borel Q.P Q.graph Q.ν) measurable_const
    (Measurable.ite (section_nonmeagre_borel Q.P Q.graph) measurable_const measurable_const)

theorem piece_invariant (x y : Cantor) (h : s.ideal.Rel x y) : Q.piece x = Q.piece y := by
  unfold piece
  rw [Q.inv x y h]

theorem piece_positive {x : Cantor} (h : Q.piece x = 0) : 0 < Q.ν (Q.P x) := by
  by_contra hn
  unfold piece at h
  rw [if_neg hn] at h
  split at h <;> contradiction

theorem piece_nonmeagre {x : Cantor} (h : Q.piece x = 1) : ¬ IsMeagre (Q.P x) := by
  intro hn
  unfold piece at h
  rw [if_neg (not_not.mpr hn)] at h
  split at h <;> contradiction

theorem piece_compact {x : Cantor} (h : Q.piece x = 2) :
    (Q.P x).Nonempty ∧ IsSigmaCompact (Q.P x) := by
  rcases Q.sections x with k|n|p
  · exact k
  · unfold piece at h
    rw [if_pos n] at h
    split at h <;> contradiction
  · unfold piece at h
    rw [if_pos p] at h
    contradiction

/-- Precomposition changes only the parameter of the very same field. -/
def pull (e : ColumnCube s) : MixedField s where
  P := Q.P ∘ e.run
  ν := Q.ν
  prob := Q.prob
  graph := Q.graph.preimage (e.cont.measurable.prodMap measurable_id)
  inv := fun x y h => Q.inv _ _ ((e.rel x y).mpr h)
  sections := fun x => Q.sections (e.run x)

theorem pull_piece (e : ColumnCube s) (x : Cantor) :
    (Q.pull e).piece x = Q.piece (e.run x) := rfl

theorem rows (x y : Cantor) (h : rowF x y) : Q.P x = Q.P y :=
  Q.inv x y (rowF_sub_prime s h)

theorem flips (x y : Cantor) (h : (bitsDiff x y).Finite) : Q.P x = Q.P y :=
  Q.rows x y (finite_diff_rowF h)

end MixedField

theorem whole_cube_of_conull (s : PrimeStageData) {A : Set Cantor}
    (m : MeasurableSet A) (h : A ∈ ae JPCube.fairHaar) :
    ∃ e : ColumnCube s, JPCube.cube e.a e.F ⊆ A := by
  apply columnCube_exists_whole s m
  right
  have hfull : ∀ᵐ x ∂JPCube.fairHaar, x ∈ A := h
  rw [measure_congr (show A =ᵐ[JPCube.fairHaar] univ from
    hfull.mono fun _ hx => propext (iff_of_true hx trivial)), measure_univ]
  exact zero_lt_one

theorem whole_cube_of_comeager (s : PrimeStageData) {A : Set Cantor}
    (m : MeasurableSet A) (h : A ∈ residual Cantor) :
    ∃ e : ColumnCube s, JPCube.cube e.a e.F ⊆ A := by
  apply columnCube_exists_whole s m
  left
  intro hn
  obtain ⟨x,hx,hc⟩ := (dense_of_mem_residual
    (inter_mem h (show Aᶜ ∈ residual Cantor from hn))).nonempty
  exact hc hx

universe u v w

/-- A genuine common fibre of every original observation on the
recursive Dα. The centre belongs to the original ambient tape. -/
theorem observation_fibre_cube (a : CountableRank) {J : Type w} [Countable J]
    {Y : J → Type u} [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}
    (f : Observation Y H (originalStage a).control)
    (h : ∀ i, originalDiffuseControl.{u,v} (Classical.choice exists_primeEquivalenceCodeBank)
      a (H i)) :
    ∃ (center : Cantor) (r : ColumnCube (originalStage a)),
      ∀ i z, (H i).r (f.eval i center) (f.eval i (r.run z)) := by
  let L := Classical.choice exists_primeEquivalenceCodeBank
  choose t mt ht using fun i => (original_stage_both_classes L a f i (h i)).1
  let A := ⋂ i, {x | (H i).r (f.eval i x) (f.eval i (t i))}
  have hA : A ∈ ae JPCube.fairHaar := countable_iInter_mem.mpr ht
  obtain ⟨r,hr⟩ := whole_cube_of_conull (originalStage a) (MeasurableSet.iInter mt) hA
  have hr' (i : J) (z : Cantor) : (H i).r (f.eval i (r.run z)) (f.eval i (t i)) :=
    mem_iInter.mp (hr (r.range_in_cube ⟨z,rfl⟩)) i
  exact ⟨r.run (fun _ => false),r,fun i z => (H i).trans (hr' i _) ((H i).symm (hr' i z))⟩

/-- Fix any countable tuple of invariant smooth observations on a
single further continuous column copy. -/
theorem smooth_tuple_cube (s : PrimeStageData) {I : Type*} [Countable I]
    (g : I → Cantor → Cantor) (mg : ∀ i, Measurable (g i))
    (inv : ∀ i x y, s.ideal.Rel x y → g i x = g i y) :
    ∃ e : ColumnCube s, ∀ i z w, g i (e.run z) = g i (e.run w) := by
  choose c hc using fun i => (smooth_single_row_typical (g i) (mg i)
    (fun x y h => inv i x y (rowF_sub_prime s (finite_diff_rowF h)))).1
  let A := ⋂ i, {x | g i x = c i}
  have mA : MeasurableSet A := MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (mg i) measurable_const
  have hA : A ∈ ae JPCube.fairHaar := countable_iInter_mem.mpr hc
  obtain ⟨e,h⟩ := whole_cube_of_conull s mA hA
  have eq (i : I) (z : Cantor) : g i (e.run z) = c i :=
    mem_iInter.mp (h (e.range_in_cube ⟨z,rfl⟩)) i
  exact ⟨e,fun i z w => (eq i z).trans (eq i w).symm⟩

end
#print axioms MixedField.piece_borel
#print axioms MixedField.piece_invariant
#print axioms MixedField.piece_positive
#print axioms MixedField.piece_nonmeagre
#print axioms MixedField.piece_compact
#print axioms MixedField.pull_piece
#print axioms MixedField.rows
#print axioms MixedField.flips
#print axioms whole_cube_of_conull
#print axioms whole_cube_of_comeager
#print axioms observation_fibre_cube
#print axioms smooth_tuple_cube
end InvariantsUniversality.PrimeExtension
