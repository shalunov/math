module

public import SKTraceSplitHS
public import SKMehlerTraceCalendar

@[expose] public section


noncomputable section
open Set Filter Finset

namespace SK.PhysicalRenewal.Mehl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def orderedClockSum (d : ℕ→ℝ) (n : ℕ) : ℝ := ∑ i∈range (n+1), d i

def orderedOperatorWord (D : ℝ→E→L[ℝ] E) (X : E→L[ℝ] E) (d : ℕ→ℝ) : ℕ→E→L[ℝ] E
  | 0 => D (d 0)
  | n+1 => (D (d (n+1))).comp (X.comp (orderedOperatorWord D X d n))

private theorem subword_comp_le (A B : E→L[ℝ] E) {a b C : ℝ}
    (hA : ‖A‖≤Real.exp (C*a)) (hB : ‖B‖≤Real.exp (C*b)) :
    ‖A.comp B‖≤Real.exp (C*(a+b)) := by
  refine (A.opNorm_comp_le B).trans (mul_le_mul hA hB (norm_nonneg _) (Real.exp_pos _).le |>.trans_eq ?_)
  rw [←Real.exp_add,mul_add]

private theorem flip_comp_le (A : E→L[ℝ] E) {X : E→L[ℝ] E} (hX : ‖X‖≤1) :
    ‖X.comp A‖≤‖A‖ :=
  (X.opNorm_comp_le A).trans (by simpa using mul_le_mul_of_nonneg_right hX (norm_nonneg A))

theorem orderedOperatorWord_norm_le {D : ℝ→E→L[ℝ] E} {X : E→L[ℝ] E} {d : ℕ→ℝ}
    {C : ℝ} (hD : ∀ i,‖D (d i)‖≤Real.exp (C*d i)) (hX : ‖X‖≤1) (n : ℕ) :
    ‖orderedOperatorWord D X d n‖≤Real.exp (C*orderedClockSum d n) := by
  induction n with
  | zero => simpa [orderedOperatorWord,orderedClockSum] using hD 0
  | succ n hn =>
    have h := subword_comp_le (D (d (n+1))) (X.comp (orderedOperatorWord D X d n))
      (hD (n+1)) ((flip_comp_le _ hX).trans hn)
    have hs : orderedClockSum d (n+1) = d (n+1)+orderedClockSum d n := by
      unfold orderedClockSum
      rw [Finset.sum_range_succ d (n+1),add_comm]
    simpa only [orderedOperatorWord,hs] using h

/-- Exact split of the actual ordered word at any chosen compact heat
interval, with both remaining product bounds controlled by the unchanged
total calendar length. Apply at a proved longest interval to obtain
the sharp polynomial trace majorant. -/
theorem orderedOperatorWord_cut {D : ℝ→E→L[ℝ] E} {X : E→L[ℝ] E} {d : ℕ→ℝ}
    {C : ℝ} (hC : 0≤C) (hd : ∀ i,0≤d i) (hD : ∀ i,‖D (d i)‖≤Real.exp (C*d i))
    (hX : ‖X‖≤1) (n k : ℕ) (hk : k≤n) :
    ∃ A B : E→L[ℝ] E,
      orderedOperatorWord D X d n=A.comp ((D (d k)).comp B) ∧
      ‖A‖≤Real.exp (C*orderedClockSum d n) ∧ ‖B‖≤Real.exp (C*orderedClockSum d n) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k=0 := by omega
    subst k
    let I := ContinuousLinearMap.id ℝ E
    have hI : ‖I‖≤Real.exp (C*orderedClockSum d 0) := by
      refine ContinuousLinearMap.norm_id_le.trans ?_
      apply Real.one_le_exp (mul_nonneg hC (Finset.sum_nonneg (fun i _ => hd i)))
    exact ⟨I,I,by simp [orderedOperatorWord,I],hI,hI⟩
  | succ n hn =>
    have hstep : orderedClockSum d (n+1)=orderedClockSum d n+d (n+1) := by
      unfold orderedClockSum
      rw [Finset.sum_range_succ]
    have hmon : Real.exp (C*orderedClockSum d n)≤Real.exp (C*orderedClockSum d (n+1)) := by
      rw [hstep]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hd (n+1))) hC)
    by_cases hlast : k=n+1
    · subst k
      let I := ContinuousLinearMap.id ℝ E
      have hI : ‖I‖≤Real.exp (C*orderedClockSum d (n+1)) := by
        refine ContinuousLinearMap.norm_id_le.trans ?_
        exact Real.one_le_exp (mul_nonneg hC (Finset.sum_nonneg (fun i _ => hd i)))
      refine ⟨I,X.comp (orderedOperatorWord D X d n),by simp [I,orderedOperatorWord],hI,?_⟩
      exact (flip_comp_le _ hX).trans ((orderedOperatorWord_norm_le hD hX n).trans hmon)
    · have hk' : k≤n := by omega
      obtain ⟨A,B,hword,hA,hB⟩ := hn k hk'
      refine ⟨(D (d (n+1))).comp (X.comp A), B, ?_, ?_, hB.trans hmon⟩
      · rw [orderedOperatorWord,hword,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc]
      · have h := subword_comp_le (D (d (n+1))) (X.comp A) (hD (n+1)) ((flip_comp_le _ hX).trans hA)
        rw [hstep,add_comm (orderedClockSum d n) (d (n+1))]
        exact h

#print axioms orderedOperatorWord_norm_le
#print axioms orderedOperatorWord_cut
end SK.PhysicalRenewal.Mehl
