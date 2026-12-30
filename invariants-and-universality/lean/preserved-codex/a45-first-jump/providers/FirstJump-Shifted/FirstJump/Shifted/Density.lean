import FirstJump.Shifted.Game

/-! Density in a single cylinder after countably many choices. -/

open Set MeasureTheory
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 1400
open scoped symmDiff
open InvariantsUniversality.InvariantChoice.FiniteHead
open InvariantsUniversality.Chapter8.ClassHitTests
  (finiteReports rawCylinder_at rawCylinder_open tapePrefix_mem_finiteReports)
open InvariantsUniversality.Chapter8.RawBudgetGame (Word tapePrefix rawCylinder prefix_length)

def High (C : Word) (S : Set Tape) :=
  (99/100 : ℝ) * fairHaar.real (rawCylinder C) < fairHaar.real (rawCylinder C ∩ S)

theorem density {S : Set Tape} (h : MeasurableSet S) (p : 0 < fairHaar S) : ∃ C, High C S := by
  have t : 0 < fairHaar.real S := ENNReal.toReal_pos p.ne' (measure_ne_top _ _)
  obtain ⟨n,A,u,l⟩ := finite_read_approximates_borel_event h
    (show 0 < fairHaar.real S/200 by positivity)
  have lt : fairHaar.real (S ∆ A) < fairHaar.real S/200 := by
    have b := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr l
    rwa [ENNReal.toReal_ofReal (by positivity)] at b
  have low : fairHaar.real S ≤ fairHaar.real A + fairHaar.real (S ∆ A) :=
    (measureReal_mono (show S ⊆ A ∪ (S ∆ A) from fun _ hx =>
      or_iff_not_imp_left.mpr fun y => .inl ⟨hx,y⟩)).trans (measureReal_union_le _ _)
  have low' : fairHaar.real A ≤ fairHaar.real (A ∩ S) + fairHaar.real (S ∆ A) :=
    (measureReal_mono (show A ⊆ (A ∩ S) ∪ (S ∆ A) from fun _ hx =>
      or_iff_not_imp_left.mpr fun y => .inr ⟨hx,fun a => y ⟨hx,a⟩⟩)).trans (measureReal_union_le _ _)
  let R := (finiteReports n).filter (fun p => rawCylinder p ⊆ A)
  have cover : (⋃ w ∈ R, rawCylinder w) = A := by
    refine Subset.antisymm (iUnion₂_subset fun w hw => (Finset.mem_filter.mp hw).2) ?_
    intro x hx
    apply mem_iUnion₂.mpr
    refine ⟨tapePrefix x n,Finset.mem_filter.mpr ⟨tapePrefix_mem_finiteReports _ _,?_⟩,?_⟩
    · rw [rawCylinder_at]
      exact fun y hy => (u y x (PiNat.mem_cylinder_iff.mp hy)).mpr hx
    simp [rawCylinder]
  have length {w} (hw : w ∈ R) : w.length = n := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
    exact List.length_ofFn
  have dj : (↑R : Set Word).PairwiseDisjoint rawCylinder := by
    intro v hv w hw d
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    change tapePrefix x v.length = v at h₁
    change tapePrefix x w.length = w at h₂
    rw [length hv] at h₁
    rw [length hw] at h₂
    exact d (h₁.symm.trans h₂)
  have mass : fairHaar.real A = ∑ w ∈ R, fairHaar.real (rawCylinder w) := by
    rw [← cover]
    exact measureReal_biUnion_finset dj (fun w _ => (rawCylinder_open w).measurableSet)
  by_contra! no
  have small : fairHaar.real (A ∩ S) ≤ (99/100 : ℝ) * fairHaar.real A := by
    rw [mass,Finset.mul_sum,← cover,iUnion_inter]
    simp_rw [iUnion_inter]
    exact (measureReal_biUnion_finset_le R (fun w => rawCylinder w ∩ S)).trans (Finset.sum_le_sum fun w _ => le_of_not_gt (no w))
  linarith

theorem countable_density {ι : Type} [Countable ι] {P : ι → Tape → Prop}
    (m : ∀ i, MeasurableSet {t | P i t}) (h : ∀ᵐ t ∂fairHaar, ∃ i, P i t) :
    ∃ i C, High C {t | P i t} := by
  have e : ∃ i, 0 < fairHaar {t | P i t} := by
    by_contra! z
    have q : ∀ᵐ t ∂fairHaar, ∀ i, ¬ P i t := ae_all_iff.mpr fun i =>
      ae_iff.mpr (by simpa only [not_not] using nonpos_iff_eq_zero.mp (z i))
    obtain ⟨_,⟨i,a⟩,b⟩ := (h.and q).exists
    exact b i a
  obtain ⟨i,a⟩ := e
  exact ⟨i,density (m i) a⟩

end
end FirstJump.Shifted
