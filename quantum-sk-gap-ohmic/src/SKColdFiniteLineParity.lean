module
public import SKColdFiniteCoverInterval

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical ENNReal BigOperators
namespace SKCold.Current

variable {C : Type} [Fintype C] {r D : ℕ}

def lineRoot (r D : ℕ) : ↥(lineSites r D) :=
  ⟨0,Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (by unfold coverRadius; positivity),
    by unfold coverRadius; positivity⟩⟩

theorem line_epParity_eq {a b x : ↥(lineSites r D)} :
    endpointParity (a.val) (b.val) x.val=endpointParity a b x := by
  by_cases ha : x=a <;> by_cases hb : x=b <;>
    simp [endpointParity,siteParity,Pi.add_apply,ha,hb]

theorem line_natParity_in (m : LineIndex C r D → ℕ) (x : ↥(lineSites r D)) :
    natParity (lineSrc (finiteLineLabels C r D)) (lineDst (finiteLineLabels C r D)) m x.val =
      natParity finiteLineSrc finiteLineDst m x := by
  unfold natParity parity
  apply Finset.sum_congr rfl
  intro e _
  exact congrArg (fun y : Parity => (m e : Parity)*y)
    (line_epParity_eq (a := finiteLineSrc e) (b := finiteLineDst e) (x := x))

theorem line_natParity_off (m : LineIndex C r D → ℕ) {x : ℤ}
    (hx : x∉lineSites r D) :
    natParity (lineSrc (finiteLineLabels C r D)) (lineDst (finiteLineLabels C r D)) m x=0 := by
  unfold natParity parity
  apply Finset.sum_eq_zero
  intro e _
  have h1 : x≠lineSrc (finiteLineLabels C r D) e := fun h => hx (h ▸ lineSrc_mem e)
  have h2 : x≠lineDst (finiteLineLabels C r D) e := fun h => hx (h ▸ lineDst_mem e)
  simp [endpointParity,siteParity,Pi.add_apply,h1,h2]

theorem line_zero_parity_iff (m : LineIndex C r D → ℕ) :
    natParity (lineSrc (finiteLineLabels C r D)) (lineDst (finiteLineLabels C r D)) m=0 ↔
    natParity finiteLineSrc finiteLineDst m=0 := by
  constructor
  · intro h
    funext x
    rw [←line_natParity_in m x,h]
    rfl
  · intro h
    funext x
    by_cases hx : x∈lineSites r D
    · have H := line_natParity_in m ⟨x,hx⟩
      rw [h] at H
      exact H
    · exact line_natParity_off m hx

theorem line_pair_parity_iff (m : LineIndex C r D → ℕ) (a b : ↥(lineSites r D)) :
    natParity (lineSrc (finiteLineLabels C r D)) (lineDst (finiteLineLabels C r D)) m=
      endpointParity a.val b.val ↔ natParity finiteLineSrc finiteLineDst m=endpointParity a b := by
  constructor
  · intro h
    funext x
    rw [←line_natParity_in m x,h,line_epParity_eq]
  · intro h
    funext x
    by_cases hx : x∈lineSites r D
    · have H := line_natParity_in m ⟨x,hx⟩
      rw [h,←line_epParity_eq] at H
      exact H
    · have h1 : x≠a.val := fun hh => hx (hh ▸ a.property)
      have h2 : x≠b.val := fun hh => hx (hh ▸ b.property)
      rw [line_natParity_off m hx]
      simp [endpointParity,siteParity,Pi.add_apply,h1,h2]

/-- Any source outside the genuine finite line interval contributes exactly
zero to the unrestricted winding sum. -/
theorem line_sector_off_zero (J : LineIndex C r D → ℝ) {z : ℤ} (hz : z∉lineSites r D) :
    sectorCurrent (LineIndex C r D) ℤ (lineSrc (finiteLineLabels C r D))
      (lineDst (finiteLineLabels C r D)) J (endpointParity 0 z)=0 := by
  unfold sectorCurrent
  have h (m : LineIndex C r D → ℕ) :
      ¬natParity (lineSrc (finiteLineLabels C r D))
        (lineDst (finiteLineLabels C r D)) m=endpointParity 0 z := by
    intro h
    have H := congrFun h z
    have hz0 : z≠0 := fun h' => hz (h' ▸ (lineRoot r D).property)
    simp only [line_natParity_off m hz,endpointParity,Pi.add_apply,siteParity,if_neg hz0,zero_add] at H
    exact zero_ne_one H
  simp [h]

theorem line_sector_zero_eq (J : LineIndex C r D → ℝ) :
    sectorCurrent (LineIndex C r D) ℤ (lineSrc (finiteLineLabels C r D))
      (lineDst (finiteLineLabels C r D)) J 0 =
    singleSectorWeight finiteLineSrc finiteLineDst J 0 := by
  unfold sectorCurrent singleSectorWeight singleWeightR
  apply tsum_congr
  intro m
  change ENNReal.ofReal
      (if natParity (lineSrc (finiteLineLabels C r D)) (lineDst (finiteLineLabels C r D)) m=0
        then currentW J m else 0)=
    ENNReal.ofReal (if natParity finiteLineSrc finiteLineDst m=0 then currentW J m else 0)
  simp only [line_zero_parity_iff]

theorem line_sector_pair_eq (J : LineIndex C r D → ℝ) (a b : ↥(lineSites r D)) :
    sectorCurrent (LineIndex C r D) ℤ (lineSrc (finiteLineLabels C r D))
      (lineDst (finiteLineLabels C r D)) J (endpointParity a.val b.val) =
    singleSectorWeight finiteLineSrc finiteLineDst J (endpointParity a b) := by
  unfold sectorCurrent singleSectorWeight singleWeightR
  apply tsum_congr
  intro m
  change ENNReal.ofReal
      (if natParity (lineSrc (finiteLineLabels C r D)) (lineDst (finiteLineLabels C r D)) m=
        endpointParity a.val b.val then currentW J m else 0)=
    ENNReal.ofReal (if natParity finiteLineSrc finiteLineDst m=endpointParity a b
      then currentW J m else 0)
  simp only [line_pair_parity_iff]

end SKCold.Current
end

#print axioms SKCold.Current.line_sector_off_zero
#print axioms SKCold.Current.line_sector_pair_eq
