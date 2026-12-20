module
public import SKColdOpenCropMarkovLaw

@[expose] public section
noncomputable section
open Finset MeasureTheory Set Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

def centeredOffset {n : ℕ} (a j : Fin (n+1)) : ℤ := (j.val:ℤ)-a.val

theorem centeredOpenSite_offset {n : ℕ} (h : ℝ) (a j : Fin (n+1)) :
    centeredOpenSite h a j=h*(centeredOffset a j:ℝ) := by
  simp [centeredOpenSite,centeredOffset]

def centeredActiveEquiv {n : ℕ} (a : Fin (n+1)) (S : ℤ→Prop)
    (hS : ∀ z,S z→-(a.val:ℤ)≤z ∧ z≤(n:ℤ)-a.val) :
    {j : Fin (n+1) // S (centeredOffset a j)} ≃ {z : ℤ // S z} where
  toFun j := ⟨centeredOffset a j.val,j.property⟩
  invFun z := by
    have hz := hS z z.property
    let j : Fin (n+1) := ⟨((a.val:ℤ)+z.val).toNat,by omega⟩
    have hj : centeredOffset a j=z.val := by
      unfold centeredOffset
      change ((((a.val:ℤ)+z.val).toNat:ℕ):ℤ)-a.val=z.val
      rw [Int.toNat_of_nonneg (by omega : 0≤(a.val:ℤ)+z.val)]
      omega
    exact ⟨j,hj.symm ▸ z.property⟩
  left_inv j := by
    apply Subtype.ext
    apply Fin.ext
    change ((a.val:ℤ)+centeredOffset a j.val).toNat=j.val.val
    unfold centeredOffset
    omega
  right_inv z := by
    apply Subtype.ext
    have hz := hS z z.property
    change ((((a.val:ℤ)+z.val).toNat:ℕ):ℤ)-a.val=z.val
    rw [Int.toNat_of_nonneg (by omega : 0≤(a.val:ℤ)+z.val)]
    omega

def onOffsetArray {n : ℕ} (a : Fin (n+1)) (S : ℤ→Prop) (W : ℤ→ℤ→ℝ)
    (i j : Fin (n+1)) : ℝ :=
  if S (centeredOffset a i) ∧ S (centeredOffset a j) then W (centeredOffset a i) (centeredOffset a j) else 0

private theorem sum_active_only {V : Type} [Fintype V] (p : V→Prop) (F : V→ℝ) :
    (∑ j : V,if p j then F j else 0)=∑ j : {v // p v},F j.val := by
  rw [←Fintype.sum_subtype_add_sum_subtype p (fun j=>if p j then F j else 0)]
  have hP : (∑ j : {v // p v},if p j.val then F j.val else 0)=∑ j : {v // p v},F j.val := by
    apply Finset.sum_congr rfl
    intro j _
    exact if_pos j.property
  have h : (∑ j : {v // ¬p v},if p j.val then F j.val else 0)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg j.property
  rw [hP,h,add_zero]

private theorem offsetArray_on_active {n : ℕ} (a : Fin (n+1)) (S : ℤ→Prop)
    (W : ℤ→ℤ→ℝ) (f : ℤ→ℝ) :
    (∑ i : Fin (n+1),∑ j : Fin (n+1),onOffsetArray a S W i j*
      (f (centeredOffset a i)*f (centeredOffset a j))) =
      ∑ i : {i : Fin (n+1) // S (centeredOffset a i)},
        ∑ j : {j : Fin (n+1) // S (centeredOffset a j)},
          W (centeredOffset a i) (centeredOffset a j)*(f (centeredOffset a i)*f (centeredOffset a j)) := by
  have hx (i : Fin (n+1)) :
      (∑ j : Fin (n+1),onOffsetArray a S W i j*(f (centeredOffset a i)*f (centeredOffset a j))) =
      if S (centeredOffset a i) then
        ∑ j : {j : Fin (n+1) // S (centeredOffset a j)},
          W (centeredOffset a i) (centeredOffset a j)*(f (centeredOffset a i)*f (centeredOffset a j))
      else 0 := by
    by_cases hi : S (centeredOffset a i)
    · rw [if_pos hi]
      have hEq (j : Fin (n+1)) : onOffsetArray a S W i j*(f (centeredOffset a i)*f (centeredOffset a j)) =
          if S (centeredOffset a j) then W (centeredOffset a i) (centeredOffset a j)*
            (f (centeredOffset a i)*f (centeredOffset a j)) else 0 := by
        by_cases hj : S (centeredOffset a j) <;> simp [onOffsetArray,hi,hj]
      simp_rw [hEq]
      exact sum_active_only _ _
    · simp [onOffsetArray,hi]
  simp_rw [hx]
  exact sum_active_only _ _

/-- A common supported ordered interaction is exactly the same
pathwise function under any larger centered physical free grid. This
is projective consistency of sample coordinates, not an assumption
of independent exterior spins or uncorrelated Markov tails. -/
theorem offset_supported_crop_transport {n m : ℕ} (a : Fin (n+1)) (b : Fin (m+1))
    (S : ℤ→Prop) (W : ℤ→ℤ→ℝ)
    (hA : ∀ z,S z→-(a.val:ℤ)≤z ∧ z≤(n:ℤ)-a.val)
    (hB : ∀ z,S z→-(b.val:ℤ)≤z ∧ z≤(m:ℤ)-b.val)
    (h : ℝ) (y : PathP) :
    boolArrayAction (onOffsetArray a S W) (sampleP (centeredOpenSite h a) y)=
      boolArrayAction (onOffsetArray b S W) (sampleP (centeredOpenSite h b) y) := by
  let f (z : ℤ) := signP y (h*(z:ℝ))
  have ha (i : Fin (n+1)) : sg (sampleP (centeredOpenSite h a) y i)=f (centeredOffset a i) := by
    change signP y (centeredOpenSite h a i)=_
    rw [centeredOpenSite_offset]
  have hb (i : Fin (m+1)) : sg (sampleP (centeredOpenSite h b) y i)=f (centeredOffset b i) := by
    change signP y (centeredOpenSite h b i)=_
    rw [centeredOpenSite_offset]
  unfold boolArrayAction
  simp only [ha,hb,offsetArray_on_active]
  let E := (centeredActiveEquiv a S hA).trans (centeredActiveEquiv b S hB).symm
  have hh (i : {i : Fin (n+1) // S (centeredOffset a i)}) :
      centeredOffset b (E i).val=centeredOffset a i.val := by
    exact congrArg Subtype.val ((centeredActiveEquiv b S hB).apply_symm_apply
      (centeredActiveEquiv a S hA i))
  apply Fintype.sum_equiv E
  intro i
  apply Fintype.sum_equiv E
  intro j
  rw [hh,hh]

end SKCold.Current
end

#print axioms SKCold.Current.offset_supported_crop_transport
