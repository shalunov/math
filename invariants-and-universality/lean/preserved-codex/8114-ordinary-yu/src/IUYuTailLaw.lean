import IUYuStageTiles
import IUYuOrbitFinish

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

open InvariantsUniversality.Chapter8.RawBudgetGame (rawCylinder_eq rawCylinder_closed)
open InvariantsUniversality.Chapter8.ClassHitTests (bitCylinder bitCylinder_isClopen
  readBlock bitCylinder_append)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation
  (rawCylinderBank rawCylinderBank_basis rawCylinderBank_pi)

def tailAt (n : ℕ) (r : Tape) : Tape := fun i => r (i+n)
theorem tail_meas (n : ℕ) : Measurable (tailAt n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i+n)

theorem restricted_tail (w : Word) :
    (fairHaar.restrict (rawCylinder w)).map (tailAt w.length) =
    fairHaar (rawCylinder w) • fairHaar := by
  let v := fun i : Fin w.length => w[i.val]
  have hw : rawCylinder w = bitCylinder v := by
    rw [rawCylinder_eq]
    ext x
    simp [bitCylinder,v]
  apply MeasureTheory.ext_of_generate_finite rawCylinderBank
    ((BorelSpace.measurable_eq : (inferInstance : MeasurableSpace Tape) = borel _).trans
      rawCylinderBank_basis.borel_eq_generateFrom) rawCylinderBank_pi
  · rintro _ ⟨n,a,rfl⟩
    have he : tailAt w.length ⁻¹' bitCylinder a = readBlock w.length n ⁻¹' {a} := by
      ext x
      change (∀ i : Fin n, x (i.val+w.length) = a i) ↔ readBlock w.length n x = a
      rw [funext_iff]
      simp only [readBlock,add_comm]
    have m := (bitCylinder_isClopen a).1.measurableSet
    rw [Measure.map_apply (tail_meas _) m,Measure.restrict_apply (m.preimage (tail_meas _)),
      hw,inter_comm,he,← bitCylinder_append,Measure.smul_apply,smul_eq_mul]
    simp only [bitCylinder,originalFairPrefix844,pow_add]
    exact ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness))
  rw [Measure.map_apply (tail_meas _) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.smul_apply,
    smul_eq_mul,measure_univ,mul_one]

theorem cell_disjoint (n : ℕ) (A : Tape → Prop) :
    (↑(tiles n A) : Set Word).PairwiseDisjoint rawCylinder := by
  intro u hu v hv hne
  apply disjoint_left.mpr
  intro y hy hz
  change tapePrefix y u.length = u at hy
  change tapePrefix y v.length = v at hz
  rw [tile_length hu] at hy
  rw [tile_length hv] at hz
  exact hne (hy.symm.trans hz)

theorem after_read {n : ℕ} {A : Set Tape} (h : Reads n A) {B : Set Tape} (m : MeasurableSet B) :
    fairHaar (A ∩ tailAt n ⁻¹' B) = fairHaar A * fairHaar B := by
  let D := tailAt n ⁻¹' B
  have md : MeasurableSet D := m.preimage (tail_meas _)
  have hd : (↑(tiles n A) : Set Word).PairwiseDisjoint (fun w => rawCylinder w ∩ D) :=
    fun _ ha _ hb ne => (cell_disjoint n A ha hb ne).mono inter_subset_left inter_subset_left
  have he : A = ⋃ w ∈ tiles n A, rawCylinder w := Set.ext fun y => (tiles_mem h y).symm
  rw [he,iUnion_inter,measure_biUnion_finset (cell_disjoint n A)
    (fun w _ => (rawCylinder_closed w).measurableSet),Finset.sum_mul]
  simp_rw [iUnion_inter]
  rw [measure_biUnion_finset hd (fun w _ => (rawCylinder_closed w).measurableSet.inter md)]
  refine Finset.sum_congr rfl fun w hw => ?_
  have ht := congrArg (fun μ : Measure Tape => μ B) (restricted_tail w)
  rw [Measure.map_apply (tail_meas _) m,Measure.restrict_apply (m.preimage (tail_meas _)),
    Measure.smul_apply,smul_eq_mul,inter_comm,tile_length hw] at ht
  exact ht

/-- A failure is charged to the least prefix length at which the tree bit is off. -/
def failed (t : Tape) (n : ℕ) (y : Tape) : Prop :=
  tapeNat t (Encodable.encode (tapePrefix y n)) = 0
def firstFail (t : Tape) (n : ℕ) : Set Tape :=
  {y | failed t n y ∧ ∀ m < n, ¬ failed t m y}

theorem first_reads (t : Tape) (n : ℕ) : Reads n (firstFail t n) := by
  rintro y z he ⟨h,hs⟩
  have hf (m) (hm : m ≤ n) : failed t m y = failed t m z := by
    unfold failed
    rw [prefix_eq (n:=m) (y:=y) (z:=z) (fun i hi => he i (hi.trans_le hm))]
  exact ⟨hf n le_rfl ▸ h,fun m hm => hf m hm.le ▸ hs m hm⟩

theorem first_meas (t : Tape) (n : ℕ) : MeasurableSet (firstFail t n) := by
  have e : (tiles n (firstFail t n)).carrier = firstFail t n :=
    Set.ext (tiles_mem (first_reads t n))
  rw [← e]
  exact (ClopenCode.carrier_clopen _).1.measurableSet

theorem first_union (t : Tape) : (⋃ n, firstFail t n) = (treeBody t)ᶜ := by
  ext y
  have hf (n) : failed t n y ↔ ¬ t (Encodable.encode (tapePrefix y n)) = true := by
    simp [failed,tapeNat]
  rw [mem_iUnion,mem_compl_iff]
  constructor
  · rintro ⟨n,h,_⟩ hy
    exact (hf n).mp h (hy n)
  · intro h
    have e : ∃ n, failed t n y := by
      simpa only [treeBody,mem_ofPred_eq,not_forall,← hf] using h
    exact ⟨_,Nat.find_spec e,fun _ hj => Nat.find_min e hj⟩

theorem first_disjoint (t : Tape) : Pairwise (Function.onFun Disjoint (firstFail t)) := by
  intro i j h
  apply disjoint_left.mpr
  intro y u v
  rcases h.lt_or_gt with h|h
  · exact v.2 i h u.1
  exact u.2 j h v.1

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
