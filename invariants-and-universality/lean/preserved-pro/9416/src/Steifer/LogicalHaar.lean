import Steifer.Columns
import Steifer.FiniteRead
import Mathlib.Basic.Denumerable
import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Set.SymmDiff

open Set Function MeasureTheory
open scoped ENNReal Classical symmDiff

noncomputable section

namespace InvariantsUniversality.JPCube

def fairBit9416 : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure fairBit9416 where
  measure_univ := by
    simp only [fairBit9416,Measure.smul_apply,Measure.add_apply,measure_univ,
      smul_eq_mul,mul_add,mul_one,ENNReal.inv_two_add_inv_two]

theorem fairBit9416_value (b : Bool) : fairBit9416 {b} = (2:ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fairBit9416]

theorem fairBit9416_xor (b : Bool) :
    fairBit9416.map (fun a => Bool.xor a b) = fairBit9416 := by
  rw [fairBit9416, Measure.map_smul _ (measurable_of_countable _).aemeasurable, Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_dirac' (measurable_of_countable _), Measure.map_dirac' (measurable_of_countable _)]
  cases b <;> simp [add_comm]

def fairHaar : Measure Cantor := Measure.infinitePi (fun _ => fairBit9416)

instance : IsProbabilityMeasure fairHaar := by unfold fairHaar; infer_instance

end InvariantsUniversality.JPCube

open InvariantsUniversality.JPCube
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

def logicalHaarIndex : LogicalColumnAddress ≃ ℕ := Classical.choice inferInstance

def unpackLogicalHaarBits (x : Tape) : LogicalColumnTape := x ∘ logicalHaarIndex

theorem unpackLogicalHaarBits_measurable : Measurable unpackLogicalHaarBits :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

def actualLogicalHaar : Measure LogicalColumnTape := fairHaar.map unpackLogicalHaarBits

instance : IsProbabilityMeasure actualLogicalHaar where
  measure_univ := by rw [actualLogicalHaar, Measure.map_apply unpackLogicalHaarBits_measurable MeasurableSet.univ, preimage_univ, measure_univ]

private theorem reindex_fair {ι κ : Type} (e : ι ≃ κ) :
    (Measure.infinitePi (fun _ : κ => fairBit9416)).map
      (fun x i => x (e i)) = Measure.infinitePi (fun _ : ι => fairBit9416) := by
  have he : (fun (x : κ → Bool) i => x (e i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => Bool) e.symm) := by
    funext x i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply, e.apply_symm_apply]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ => fairBit9416) e.symm

private theorem logicalHaar_pi :
    actualLogicalHaar = Measure.infinitePi (fun _ : LogicalColumnAddress => fairBit9416) :=
  reindex_fair logicalHaarIndex

theorem logicalHaarCoordinateReindex_measurable (e : Equiv.Perm LogicalColumnAddress) :
    Measurable (logicalHaarCoordinateReindex e) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem actualLogicalHaar_reindex_preserves (e : Equiv.Perm LogicalColumnAddress) :
    actualLogicalHaar.map (logicalHaarCoordinateReindex e) = actualLogicalHaar := by
  rw [logicalHaar_pi]
  exact reindex_fair e

theorem actualSteiferLogicalFlip_measurable (b : Tape) (m : ℕ) :
    Measurable (actualSteiferLogicalFlip b m) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun a => Bool.xor a
      (if 0 ≤ (m:ℤ) + i.1 then b ((m:ℤ)+i.1).toNat else false))).comp (measurable_pi_apply i)

theorem actualLogicalHaar_rowMask_preserves (b : Tape) (m : ℕ) :
    actualLogicalHaar.map (actualSteiferLogicalFlip b m) = actualLogicalHaar := by
  let f (p : LogicalColumnAddress) (a : Bool) :=
    Bool.xor a (if 0 ≤ (m:ℤ) + p.1 then b ((m:ℤ)+p.1).toNat else false)
  rw [logicalHaar_pi]
  change (Measure.infinitePi (fun _ => fairBit9416)).map (fun x p => f p (x p)) = _
  rw [Measure.infinitePi_map_pi _ (f := f) (fun _ => measurable_of_countable _)]
  have h (p : LogicalColumnAddress) : fairBit9416.map (f p) = fairBit9416 :=
    fairBit9416_xor _
  simp_rw [h]

def logicalPanelRead (S : Finset LogicalColumnAddress) (z : LogicalColumnTape) : S → Bool :=
  fun i => z i.val

def logicalPanelCell (S : Finset LogicalColumnAddress) (v : S → Bool) : Set LogicalColumnTape :=
  logicalPanelRead S ⁻¹' {v}

theorem logicalPanelCell_measurable (S : Finset LogicalColumnAddress) (v : S → Bool) :
    MeasurableSet (logicalPanelCell S v) :=
  (measurableSet_singleton v).preimage (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)

theorem logicalPanelCell_uniform (S : Finset LogicalColumnAddress) (v : S → Bool) :
    actualLogicalHaar (logicalPanelCell S v) = (Fintype.card (S → Bool) : ℝ≥0∞)⁻¹ := by
  have hm : Measurable (logicalPanelRead S) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  rw [logicalHaar_pi,logicalPanelCell,← Measure.map_apply hm (measurableSet_singleton v)]
  change ((Measure.infinitePi (fun _ : LogicalColumnAddress => fairBit9416)).map S.restrict) {v} = _
  rw [Measure.infinitePi_map_restrict,Measure.pi_singleton]
  simp [fairBit9416_value,ENNReal.inv_pow]

def PrefixDetermines (n : ℕ) (C : Set Tape) : Prop :=
  ∀ x y : Tape, (∀ i < n, x i = y i) → (x ∈ C ↔ y ∈ C)

theorem prefixDetermines_measurable {n : ℕ} {C : Set Tape} (h : PrefixDetermines n C) :
    MeasurableSet C := by
  have m : Measurable (actualFinitePrefix n) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have he : C = actualFinitePrefix n ⁻¹' (actualFinitePrefix n '' C) := by
    refine Set.Subset.antisymm (subset_preimage_image _ _) ?_
    rintro x ⟨y,hy,hxy⟩
    exact (h y x fun i hi => congrFun hxy ⟨i,hi⟩).mp hy
  rw [he]
  exact m (Set.to_countable _).measurableSet

theorem arbitraryBorel_finitePrefix_approx (μ : Measure Tape) [IsFiniteMeasure μ] {B : Set Tape}
    (mB : MeasurableSet B) {ε : ℝ} (he : 0 < ε) :
    ∃ C : Set Tape, (∃ n, PrefixDetermines n C) ∧ μ.real (C ∆ B) < ε := by
  let H (x : Tape) : ℕ := if x ∈ B then 1 else 0
  have hH : Measurable H := Measurable.ite mB measurable_const measurable_const
  obtain ⟨n,T,hT⟩ := steiferActualNumericPrefixTable_for_arbitraryBorel μ H hH he
  let C := {x | T (actualFinitePrefix n x) = 1}
  refine ⟨C,⟨n,fun x y h => ?_⟩, lt_of_le_of_lt (measureReal_mono ?_) hT⟩
  · have e : actualFinitePrefix n x = actualFinitePrefix n y := funext fun i => h i.val i.isLt
    simp [C,e]
  · intro x hx
    change T (actualFinitePrefix n x) ≠ H x
    intro heq
    by_cases h : x ∈ B <;> simp [C,Set.mem_symmDiff,h,heq,H] at hx

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns
end
