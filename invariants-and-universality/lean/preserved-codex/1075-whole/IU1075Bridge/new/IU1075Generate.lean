import IUBernoulli1075

/-! Integral elimination in the literal determinant-one group. -/
namespace IU1075.Elementary
open IU1075.Source Matrix.SpecialLinearGroup
abbrev Idx := Fin 3

variable {i j : Idx}
abbrev T (h : i ≠ j) (t : ℤ) : SL := transvection h t

theorem at_row (h : i ≠ j) (t : ℤ) (A : SL) (k : Idx) :
    (T h t * A).val i k = A.val i k + t * A.val j k :=
  Matrix.transvection_mul_apply_same i j k t _

theorem off_row (h : i ≠ j) (t : ℤ) (A : SL) (k l : Idx) (hk : k ≠ i) :
    (T h t * A).val k l = A.val k l :=
  Matrix.transvection_mul_apply_of_ne i j k l hk t _

variable (H : Subgroup SL)
  (gen : ∀ (i j : Idx) (h : i ≠ j), T h 1 ∈ H)
include gen

theorem all_coeff (h : i ≠ j) (n : ℤ) : T h n ∈ H := by
  induction n using Int.induction_on with
  | zero =>
    have e : T h 0 = 1 := by
      apply mul_left_cancel (a := T h 1)
      rw [mul_one,←transvection_add,add_zero]
    rw [e]
    exact H.one_mem
  | succ n ih =>
    rw [T,transvection_add]
    exact H.mul_mem ih (gen i j h)
  | pred n ih =>
    rw [sub_eq_add_neg,T,transvection_add,←transvection_inv h (1 : ℤ)]
    exact H.mul_mem ih (H.inv_mem (gen i j h))

theorem reversible (h : i ≠ j) (n : ℤ) (A : SL) :
    T h n * A ∈ H ↔ A ∈ H := by
  have m := all_coeff H gen h n
  exact ⟨fun k => by simpa using H.mul_mem (H.inv_mem m) k,H.mul_mem m⟩

/-- Euclidean reduction of two rows in column c. All other rows, and
the common zero columns of this pair, are preserved. -/
theorem clear_pair {i j : Idx} (c : Idx) (A : SL) (h : i ≠ j) :
    ∃ B : SL, (B ∈ H ↔ A ∈ H) ∧ 0 ≤ B.val i c ∧ B.val j c = 0 ∧
      (∀ k, k ≠ i → k ≠ j → ∀ l, B.val k l = A.val k l) ∧
      ∀ l, A.val i l = 0 → A.val j l = 0 → B.val i l = 0 ∧ B.val j l = 0 := by
  by_cases z : A.val j c = 0
  · by_cases pos : 0 ≤ A.val i c
    · exact ⟨A,Iff.rfl,pos,z,fun _ _ _ _ => rfl,fun _ u v => ⟨u,v⟩⟩
    refine ⟨T h.symm (-1) * (T h 2 * (T h.symm (-1) * A)),?_,?_,?_,?_,?_⟩
    · simp only [reversible H gen]
    · rw [off_row _ _ _ _ _ h,at_row,off_row _ _ _ _ _ h,at_row,z]
      omega
    · rw [at_row,off_row _ _ _ _ _ h.symm,at_row,at_row,off_row _ _ _ _ _ h,at_row,z]
      ring
    · intro k hi hj l
      rw [off_row _ _ _ _ _ hj,off_row _ _ _ _ _ hi,off_row _ _ _ _ _ hj]
    intro l u v
    simp only [at_row,off_row _ _ _ _ _ h,off_row _ _ _ _ _ h.symm,u,v,
      mul_zero,add_zero,and_self]
  let a := A.val i c
  let b := A.val j c
  let P := T h (-(a/b)) * A
  have lt : (P.val i c).natAbs < (A.val j c).natAbs := by
    have e : P.val i c = a % b := by
      rw [show P = T h (-(a/b)) * A from rfl,at_row,Int.emod_def]
      change a + -(a/b) * b = a - b * (a/b)
      ring
    rw [e]
    have lo := Int.emod_nonneg a (show b ≠ 0 from z)
    have hi := Int.emod_lt a (show b ≠ 0 from z)
    change (a % b).natAbs < b.natAbs
    omega
  obtain ⟨B,m,p,q,off,keep⟩ := clear_pair c P h.symm
  refine ⟨T h.symm (-1) * (T h 1 * B),?_,?_,?_,?_,?_⟩
  · rw [reversible H gen,reversible H gen,m]
    exact reversible H gen _ _ _
  · rw [off_row _ _ _ _ _ h,at_row,q,zero_add,one_mul]
    exact p
  · rw [at_row,off_row _ _ _ _ _ h.symm,at_row,q]
    ring
  · intro k hi hj l
    rw [off_row _ _ _ _ _ hj,off_row _ _ _ _ _ hi,off k hj hi l]
    exact off_row _ _ _ _ _ hi
  intro l u v
  have z1 : P.val i l = 0 := by simp [P,at_row,u,v]
  have z2 : P.val j l = 0 := by rw [show P = T h (-(a/b)) * A from rfl,off_row _ _ _ _ _ h.symm,v]
  obtain ⟨bj,bi⟩ := keep l z2 z1
  simp only [at_row,off_row _ _ _ _ _ h,off_row _ _ _ _ _ h.symm,bi,bj,
    mul_zero,add_zero,and_self]
termination_by (A.val j c).natAbs

theorem generate (A : SL) : A ∈ H := by
  obtain ⟨B,mB,_,b,_,_⟩ := clear_pair H gen 0 A (show (0:Idx) ≠ 1 by decide)
  obtain ⟨C,mC,p,c,offC,_⟩ := clear_pair H gen 0 B (show (0:Idx) ≠ 2 by decide)
  obtain ⟨D,mD,q,d,offD,keep⟩ := clear_pair H gen 1 C (show (1:Idx) ≠ 2 by decide)
  have p' : 0 ≤ D.val 0 0 := by rw [offD 0 (by decide) (by decide)]; exact p
  have u : C.val 1 0 = 0 := by rw [offC 1 (by decide) (by decide),b]
  obtain ⟨x,y⟩ := keep 0 u c
  have det := D.property
  rw [Matrix.det_fin_three] at det
  simp only [x,y,d,mul_zero,zero_mul,sub_zero,add_zero] at det
  have one (a b : ℤ) (e : a*b = 1) (h : 0 ≤ a) : a = 1 := by
    have k : IsUnit a := isUnit_iff_exists_inv.mpr ⟨b,e⟩
    have := Int.isUnit_iff.mp k
    omega
  have a0 := one _ _ ((mul_assoc _ _ _).symm.trans det) p'
  rw [a0,one_mul] at det
  have a1 := one _ _ det q
  rw [a1,one_mul] at det
  have h01 : (0:Idx) ≠ 1 := by decide
  have h02 : (0:Idx) ≠ 2 := by decide
  have h12 : (1:Idx) ≠ 2 := by decide
  let R := T h01 (-D.val 0 1) * (T h02 (-D.val 0 2) * (T h12 (-D.val 1 2) * D))
  have er : R = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [R,at_row,off_row,h01,h02,h12,h01.symm,h02.symm,h12.symm,
        x,y,d,a0,a1,det]
  have mr : R ∈ H := er.symm ▸ H.one_mem
  unfold R at mr
  rwa [reversible H gen,reversible H gen,reversible H gen,mD,mC,mB] at mr

end IU1075.Elementary
