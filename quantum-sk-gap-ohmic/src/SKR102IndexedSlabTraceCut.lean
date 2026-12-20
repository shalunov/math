module

public import SKOriginalMarkedSpinPath

@[expose] public section


noncomputable section
open Set Filter Finset

namespace SK.PhysicalRenewal.Mehl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def r102IndexedHeatWord (D X : ℕ→E→L[ℝ] E) : ℕ→E→L[ℝ] E
  | 0 => D 0
  | n+1 => (D (n+1)).comp ((X (n+1)).comp (r102IndexedHeatWord D X n))

private theorem indexed_marked_comp_le (A B : E→L[ℝ] E) {a b C : ℝ}
    (hA : ‖A‖≤Real.exp (C*a)) (hB : ‖B‖≤Real.exp (C*b)) :
    ‖A.comp B‖≤Real.exp (C*(a+b)) := by
  refine (A.opNorm_comp_le B).trans (mul_le_mul hA hB (norm_nonneg _) (Real.exp_pos _).le |>.trans_eq ?_)
  rw [←Real.exp_add,mul_add]

private theorem indexed_insert_comp_le (A : E→L[ℝ] E) {X : E→L[ℝ] E} (hX : ‖X‖≤1) :
    ‖X.comp A‖≤‖A‖ :=
  (X.opNorm_comp_le A).trans (by simpa using mul_le_mul_of_nonneg_right hX (norm_nonneg A))

theorem r102IndexedHeatWord_norm_le {D : ℕ→E→L[ℝ] E} {X : ℕ→E→L[ℝ] E} {d : ℕ→ℝ}
    {C : ℝ} (hD : ∀ i,‖D i‖≤Real.exp (C*d i)) (hX : ∀ k,‖X k‖≤1) (n : ℕ) :
    ‖r102IndexedHeatWord D X n‖≤Real.exp (C*orderedClockSum d n) := by
  induction n with
  | zero => simpa [r102IndexedHeatWord,orderedClockSum] using hD 0
  | succ n hn =>
    have h := indexed_marked_comp_le (D (n+1)) ((X (n+1)).comp (r102IndexedHeatWord D X n))
      (hD (n+1)) ((indexed_insert_comp_le _ (hX (n+1))).trans hn)
    have hs : orderedClockSum d (n+1) = d (n+1)+orderedClockSum d n := by
      unfold orderedClockSum
      rw [Finset.sum_range_succ d (n+1),add_comm]
    simpa only [r102IndexedHeatWord,hs] using h

/-- Longest-interval cut for possibly unequal indexed diagonal heats with norm-bounded
true insertions. One can now retain two different physical measurement
operators at specific cuts rather than treating them as extra transverse flips. -/
theorem r102IndexedHeatWord_cut {D : ℕ→E→L[ℝ] E} {X : ℕ→E→L[ℝ] E} {d : ℕ→ℝ}
    {C : ℝ} (hC : 0≤C) (hd : ∀ i,0≤d i) (hD : ∀ i,‖D i‖≤Real.exp (C*d i))
    (hX : ∀ k,‖X k‖≤1) (n k : ℕ) (hk : k≤n) :
    ∃ A B : E→L[ℝ] E,
      r102IndexedHeatWord D X n=A.comp ((D k).comp B) ∧
      ‖A‖≤Real.exp (C*orderedClockSum d n) ∧ ‖B‖≤Real.exp (C*orderedClockSum d n) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k=0 := by omega
    subst k
    let I := ContinuousLinearMap.id ℝ E
    have hI : ‖I‖≤Real.exp (C*orderedClockSum d 0) := by
      refine ContinuousLinearMap.norm_id_le.trans ?_
      apply Real.one_le_exp (mul_nonneg hC (Finset.sum_nonneg (fun i _ => hd i)))
    exact ⟨I,I,by simp [r102IndexedHeatWord,I],hI,hI⟩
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
      refine ⟨I,(X (n+1)).comp (r102IndexedHeatWord D X n),by simp [I,r102IndexedHeatWord],hI,?_⟩
      exact (indexed_insert_comp_le _ (hX (n+1))).trans ((r102IndexedHeatWord_norm_le hD hX n).trans hmon)
    · have hk' : k≤n := by omega
      obtain ⟨A,B,hword,hA,hB⟩ := hn k hk'
      refine ⟨(D (n+1)).comp ((X (n+1)).comp A), B, ?_, ?_, hB.trans hmon⟩
      · rw [r102IndexedHeatWord,hword,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc]
      · have h := indexed_marked_comp_le (D (n+1)) ((X (n+1)).comp A) (hD (n+1)) ((indexed_insert_comp_le _ (hX (n+1))).trans hA)
        rw [hstep,add_comm (orderedClockSum d n) (d (n+1))]
        exact h

end SK.PhysicalRenewal.Mehl

namespace SK.PhysicalRenewal.Mehl

open scoped InnerProductSpace ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- No assumption that equal duration gaps have the same heat. On a
single longest actual interval, the remaining bounded factors are
removed using the genuine Hilbert–Schmidt split. -/
theorem r102_indexed_heat_word_absolute {I : Type*} (b : HilbertBasis I ℝ E)
    {D X : ℕ→E→L[ℝ] E} {d : ℕ→ℝ} {C M β : ℝ}
    (hC : 0≤C) (n : ℕ)
    (hd : ∀i,0<d i) (hs : (∑ i : Fin (n+1),d i)=β)
    (hD : ∀i,‖D i‖≤Real.exp (C*d i)) (hX : ∀i,‖X i‖≤1)
    (hLargest : ∀ i : Fin (n+1),d i≤β→β≤((n:ℝ)+1)*d i→
      ∃ S : E→L[ℝ] E,D i=(ContinuousLinearMap.adjoint S).comp S ∧
        hsMass b S≤ENNReal.ofReal M) :
    (∑' i,ENNReal.ofReal |⟪b i,r102IndexedHeatWord D X n (b i)⟫_ℝ|)≤
      ENNReal.ofReal (2*(Real.exp (C*β))^2*M) := by
  obtain ⟨k,_,havg⟩ := some_calendar_longest (fun i : Fin (n+1)=>d i)
  have hkg : β≤((n:ℝ)+1)*d k := by
    simpa only [hs,Fintype.card_fin,Nat.cast_succ] using havg
  have hbk : d k≤β := by
    rw [←hs]
    exact Finset.single_le_sum (f:=fun i : Fin (n+1)=>d i)
      (fun i _=>(hd i).le) (Finset.mem_univ k)
  obtain ⟨S,hSplit,hHS⟩ := hLargest k hbk hkg
  obtain ⟨A,B,hW,hA,hB⟩ := r102IndexedHeatWord_cut hC (fun i=>(hd i).le) hD hX n k
    (Nat.lt_succ_iff.mp k.isLt)
  have hsum : orderedClockSum d n=β := by
    rw [←hs,Finset.sum_fin_eq_sum_range]
    unfold orderedClockSum
    exact Finset.sum_congr rfl fun i hi=>by simp only [dif_pos (Finset.mem_range.mp hi)]
  rw [hsum] at hA hB
  have hAB : ‖A‖^2+‖B‖^2≤2*(Real.exp (C*β))^2 := by
    have a := pow_le_pow_left₀ (norm_nonneg _) hA 2
    have b' := pow_le_pow_left₀ (norm_nonneg _) hB 2
    linarith only [a,b']
  simp_rw [hW,hSplit,ContinuousLinearMap.comp_apply]
  exact ((split_trace_absolute b A S B).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hAB) hHS)).trans_eq
    (ENNReal.ofReal_mul (by positivity : 0≤2*(Real.exp (C*β))^2)).symm

#print axioms r102IndexedHeatWord_cut
#print axioms r102_indexed_heat_word_absolute
end SK.PhysicalRenewal.Mehl
