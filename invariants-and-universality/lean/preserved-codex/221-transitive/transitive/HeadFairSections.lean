import HeadSectionMass

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)

theorem fibre_bound (B : Basis) (F : Finset ℕ) (j m : ℕ)
    (h : fairHaar (basicOpen B) ≤ (2⁻¹ : ℝ≥0∞)^(levelNum j m)) :
    fairHaar {r | ¬ fairHaar (fibre B F r) ≤ (2⁻¹ : ℝ≥0∞)^m} ≤
      (2⁻¹ : ℝ≥0∞)^(j+m+1) := by
  let U := uncurry (blend F) ⁻¹' basicOpen B
  have meas : MeasurableSet U := (blend_meas F) (IU821Internal.basis_open B).measurableSet
  let a := fun r : Tape => fairHaar (Prod.mk r ⁻¹' U)
  have ma : Measurable a := measurable_measure_prodMk_left meas
  have cost : (∫⁻ r, a r ∂fairHaar) = fairHaar (basicOpen B) := by
    rw [show (∫⁻ r, a r ∂fairHaar) = (fairHaar.prod fairHaar) U from
      (Measure.prod_apply meas).symm]
    exact (Measure.map_apply (blend_meas F) (IU821Internal.basis_open B).measurableSet).symm.trans
      (congrArg (fun μ : Measure Tape => μ (basicOpen B)) (blend_law F))
  let ε := (2⁻¹ : ℝ≥0∞)^m
  have ne : ε ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))
  have top : ε ≠ ∞ := by unfold ε; finiteness
  have z := meas_ge_le_lintegral_div (μ:=fairHaar) ma.aemeasurable ne top
  refine (measure_mono (t:={r | ε ≤ a r}) (fun _ hr => (lt_of_not_ge hr).le)).trans (z.trans ?_)
  rw [ENNReal.div_le_iff ne top,cost]
  unfold ε
  rw [← pow_add]
  exact h

theorem exceptional_bound (B : ℕ → Basis) (F : Finset ℕ)
    (h : ∀ n, fairHaar (basicOpen (B n)) ≤ (2⁻¹ : ℝ≥0∞)^n) (j : ℕ) :
    fairHaar (exceptional B F j) ≤ (2⁻¹ : ℝ≥0∞)^j := by
  let D := fun m => {r | ¬ fairHaar (fibre (B (levelNum j m)) F r) ≤ (2⁻¹ : ℝ≥0∞)^m}
  have sub : exceptional B F j ⊆ ⋃ m, D m := fun _ hr => mem_iUnion.mpr hr
  refine (measure_mono sub).trans ((measure_iUnion_le D).trans ?_)
  refine (ENNReal.tsum_le_tsum (fun m => fibre_bound (B (levelNum j m)) F j m (h _))).trans ?_
  simp only [pow_succ,pow_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric_two]
  rw [mul_assoc,ENNReal.mul_inv_cancel (by simp) (by finiteness),mul_one]

variable [Infinite I]

def rowIDs (e : Numbering A) (F : Finset I) : Finset ℕ :=
  F.image (denseEquiv e)

theorem pack_splice (e : Numbering A) (F : Finset I) (r t : Samples A) :
    (packM e (splice F r t)).val = blend (rowIDs e F) (packM e r).val (packM e t).val := by
  funext k
  obtain ⟨a,j,rfl⟩ : ∃ a j, k = Nat.pair a j := ⟨_,_,(Nat.pair_unpair k).symm⟩
  obtain ⟨i,rfl⟩ := (denseEquiv e).surjective a
  have same : denseEquiv e i ∈ rowIDs e F ↔ i ∈ F := by simp [rowIDs]
  by_cases hi : i ∈ F <;> simp [packM,packRows,arr,splice,blend,same,hi]

/-- A conull open certificate pulls back to coded conull sections
of the relative product, with the prescribed finite rows shared. -/
theorem fair_splice_sections (e : Numbering A) (F : Finset I)
    {E : ℕ → Set Tape} (he : openSequence M E)
    (bound : ∀ n, fairHaar (E n) ≤ (2⁻¹ : ℝ≥0∞)^n) :
    Typically e .fair fun r => Typically e .fair fun t =>
      (packM e (splice F r t)).val ∉ ⋂ n, E n := by
  obtain ⟨B,hB,eq⟩ := he
  have h (n : ℕ) : fairHaar (basicOpen (B n)) ≤ (2⁻¹ : ℝ≥0∞)^n := by rw [← eq]; exact bound n
  let G := rowIDs e F
  obtain ⟨w,hw,outer⟩ := conull_unpack e (exceptional_code hB Z G) (exceptional_bound B G h)
  refine ⟨w,hw,fun r hr => ?_⟩
  have good : (packM e r).val ∉ ⋂ j, exceptional B G j := (outer _).mp hr
  obtain ⟨j,hj⟩ := not_forall.mp (mt mem_iInter.mpr good)
  have le (m : ℕ) : fairHaar (fibre (B (levelNum j m)) G (packM e r).val) ≤ (2⁻¹ : ℝ≥0∞)^m :=
    by_contra fun t => hj ⟨m,t⟩
  obtain ⟨v,hv,inner⟩ := conull_unpack e (coded_fibres hB Z G (packM e r) j) le
  refine ⟨v,hv,fun t ht bad => (inner _).mp ht (mem_iInter.mpr fun m => ?_)⟩
  have a := mem_iInter.mp bad (levelNum j m)
  rw [eq,pack_splice] at a
  exact a

end InternalRHead
