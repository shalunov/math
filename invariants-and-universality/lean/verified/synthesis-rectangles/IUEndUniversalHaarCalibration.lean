import IUEndUniversalPhysicalLimit

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section

/-- Haar translation tests are one calibrated physical readout, not a
separate optimized class of couplings. The calibration mass is exactly
one and arbitrary countable mixtures preserve both original marginals. -/
def endUniversal_HaarCalibration : EndUniversalCalibration (FairTape×FairTape) := by
  let read (p : FairTape×FairTape) : Unit⊕FairTape := Sum.inr (xorDifference p)
  have m : Measurable read := measurable_inr.comp measurable_xorDifference
  refine ⟨read,m,EndExactFairCouplings,1,zero_lt_one,ENNReal.one_ne_top,?_,?_,?_⟩
  · intro w p total hp
    let μ := Measure.sum (fun n=>w n • p n)
    have f : μ.fst=fair ℕ := by
      ext A mA
      rw [Measure.fst_apply mA]
      change Measure.sum (fun n=>w n • p n) (Prod.fst ⁻¹' A)=(fair ℕ) A
      rw [Measure.sum_apply _ (measurable_fst mA)]
      have he (n : ℕ) : (w n • p n) (Prod.fst ⁻¹' A)=w n*(fair ℕ) A := by
        rw [Measure.smul_apply,smul_eq_mul,← Measure.fst_apply mA,(hp n).1]
      simp only [he]
      rw [ENNReal.tsum_mul_right,total,one_mul]
    have s : μ.snd=fair ℕ := by
      ext A mA
      rw [Measure.snd_apply mA]
      change Measure.sum (fun n=>w n • p n) (Prod.snd ⁻¹' A)=(fair ℕ) A
      rw [Measure.sum_apply _ (measurable_snd mA)]
      have he (n : ℕ) : (w n • p n) (Prod.snd ⁻¹' A)=w n*(fair ℕ) A := by
        rw [Measure.smul_apply,smul_eq_mul,← Measure.snd_apply mA,(hp n).2]
      simp only [he]
      rw [ENNReal.tsum_mul_right,total,one_mul]
    exact ⟨f,s⟩
  · intro p hp
    have u : p Set.univ=1 := by rw [← Measure.fst_univ,hp.1,measure_univ]
    exact (measure_mono (subset_univ _)).trans_eq u
  · intro t
    refine ⟨endMenuHaarLaw t,endMenuHaarLaw_marginals t,?_⟩
    have eq : endUniversal_labelHit read {t}=xorDifference ⁻¹' {t} := by
      ext x
      simp [endUniversal_labelHit,read]
    rw [eq]
    exact endExactHaar_success_of_member (MeasurableSet.singleton t) t rfl

theorem endUniversal_HaarClassReadout_eq {X : Type*} [MeasurableSpace X]
    (K : Setoid X) (e : X→FairTape) (x : X) :
    endUniversal_classReadout endUniversal_HaarCalibration K e x=endMenuHaarEvent K e x := by
  ext p
  simp [endUniversal_classReadout,endUniversal_labelHit,endUniversal_HaarCalibration,endMenuHaarEvent]

#print axioms endUniversal_HaarCalibration
#print axioms endUniversal_HaarClassReadout_eq
end
end InvariantsUniversality.Chapter18
