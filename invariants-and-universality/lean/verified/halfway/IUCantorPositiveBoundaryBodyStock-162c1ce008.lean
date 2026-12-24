import IUCantorBoundaryBlocksStock
import IUCantorSplittingFusionStock
import Mathlib.Analysis.SpecificLimits.Basic

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

def boundaryBody (a : Cantor) : Set Cantor :=
  ⋂ n, (boundarySentinel n (a (boundaryBlockLabel n)))ᶜ

theorem boundaryBody_closed (a : Cantor) : IsClosed (boundaryBody a) :=
  isClosed_iInter fun n=>(boundarySentinel_isClopen n (a (boundaryBlockLabel n))).2.isClosed_compl

theorem boundaryBody_mem {a x : Cantor} :
    x∈boundaryBody a ↔ ∀ n,x∉boundarySentinel n (a (boundaryBlockLabel n)) := by
  simp [boundaryBody]

theorem boundaryBlockPrefix_eq {x y : Cantor} {j n : ℕ} (hj : j<n)
    (hy : y∈PiNat.cylinder x (boundaryBlockStart n)) :
    cantorBlockWord (boundaryBlockStart j) (boundaryBlockLength j) x =
    cantorBlockWord (boundaryBlockStart j) (boundaryBlockLength j) y := by
  funext i
  have hlt : boundaryBlockStart j+i.val<boundaryBlockStart n := by
    refine (Nat.add_lt_add_left i.isLt _).trans_le ?_
    rw [←boundaryBlockStart_succ]
    exact boundaryBlockStart_strict.monotone (Nat.succ_le_of_lt hj)
  exact (PiNat.mem_cylinder_iff.mp hy _ hlt).symm

theorem boundary_tail_probability_lt_prefix (a : Cantor) (n : ℕ) :
    fairHaar (⋃ j≥n, boundarySentinel j (a (boundaryBlockLabel j))) <
      ((2 : ℝ≥0∞)⁻¹)^(boundaryBlockStart n) := by
  let b : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹
  have h0 : b≠0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have ht : b≠∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hlt : b<1 := ENNReal.inv_lt_one.mpr ENNReal.one_lt_two
  have bd (j : ℕ) : b^(boundaryBlockLength (j+n))≤ b^(boundaryBlockStart n+2+j) := by
    apply pow_le_pow_right_of_le_one' hlt.le
    have he : boundaryBlockStart n≤boundaryBlockStart (j+n) :=
      boundaryBlockStart_strict.monotone (by omega)
    unfold boundaryBlockLength
    omega
  rw [Set.iUnion_ge_eq_iUnion_nat_add]
  apply (measure_iUnion_le _).trans_lt
  simp only [boundarySentinel_exact_mass]
  change ∑' j, b^(boundaryBlockLength (j+n)) < b^(boundaryBlockStart n)
  refine (ENNReal.tsum_le_tsum bd).trans_lt ?_
  simp only [pow_add,ENNReal.tsum_mul_left,show (∑' j : ℕ, b^j)=2 from ENNReal.tsum_geometric_two]
  have hb2 : b^2 * 2=b := by
    rw [pow_succ,pow_one,mul_assoc]
    change b*((2:ℝ≥0∞)⁻¹*2)=b
    rw [ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) ENNReal.ofNat_ne_top,mul_one]
  rw [mul_assoc,hb2]
  simpa only [one_mul,mul_comm] using
    (ENNReal.mul_lt_mul_left (pow_ne_zero (boundaryBlockStart n) h0) (ENNReal.pow_ne_top ht) hlt)

theorem boundary_legalPrefix_positive (a x : Cantor) (n : ℕ)
    (h : ∀ j<n,x∉boundarySentinel j (a (boundaryBlockLabel j))) :
    0<fairHaar (boundaryBody a ∩ PiNat.cylinder x (boundaryBlockStart n)) := by
  let C := PiNat.cylinder x (boundaryBlockStart n)
  let D := ⋃ j≥n, boundarySentinel j (a (boundaryBlockLabel j))
  have hCover : C ⊆ (boundaryBody a∩C) ∪ D := by
    intro y hy
    by_cases hb : y∈boundaryBody a
    · exact Or.inl ⟨hb,hy⟩
    · obtain ⟨j,hj⟩ := not_forall.mp (mt boundaryBody_mem.mpr hb)
      have hh : y∈boundarySentinel j (a (boundaryBlockLabel j)) := Classical.byContradiction hj
      have hnj : n≤j := by
        by_contra hnj
        have hp := boundaryBlockPrefix_eq (Nat.lt_of_not_ge hnj) hy
        apply h j (Nat.lt_of_not_ge hnj)
        exact hp.trans hh
      exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hnj,hh⟩⟩)
  have hm := (measure_mono (μ:=fairHaar) hCover).trans (measure_union_le _ _)
  have ht := boundary_tail_probability_lt_prefix a n
  rw [←cantorPrefixCell_exact_mass (boundaryBlockStart n) x] at ht
  by_contra hZ
  have e := nonpos_iff_eq_zero.mp (not_lt.mp hZ)
  change fairHaar (boundaryBody a∩C)=0 at e
  rw [e,zero_add] at hm
  exact (not_lt_of_ge hm) ht

theorem boundaryBody_nonempty (a : Cantor) : (boundaryBody a).Nonempty := by
  have h := boundary_legalPrefix_positive a (fun _=>false) 0 (by simp)
  have e : PiNat.cylinder (fun _=>false : Cantor) (boundaryBlockStart 0)=univ :=
    PiNat.cylinder_zero _
  rw [e,inter_univ] at h
  exact nonempty_of_measure_ne_zero h.ne'

theorem boundaryBody_positive_open (a : Cantor) {V : Set Cantor} (oV : IsOpen V)
    (hV : (boundaryBody a∩V).Nonempty) : 0<fairHaar (boundaryBody a∩V) := by
  obtain ⟨x,hx,hy⟩ := hV
  obtain ⟨L,hL⟩ := cantorCylinder_subset_open oV hy
  have hpos := boundary_legalPrefix_positive a x L (fun j _=>boundaryBody_mem.mp hx j)
  exact hpos.trans_le (measure_mono (inter_subset_inter_right _
    ((PiNat.cylinder_anti x (le_boundaryBlockStart L)).trans hL)))

#print axioms boundaryBody_nonempty
#print axioms boundaryBody_positive_open

end
end InvariantsUniversality.Chapter4.Eggleston
