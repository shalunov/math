module

public import SKFockEigenDomain

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [DecidableEq L]

abbrev Raw (L : Type*) := Index L → ℝ
abbrev RawOp (L : Type*) := Module.End ℝ (Raw L)

def move (j : L) (s : ℕ → ℕ) (q : Index L) : Index L :=
  (q.1, Function.update q.2 j (s (q.2 j)))

@[simp] theorem move_same (j : L) (s : ℕ → ℕ) (q : Index L) :
    (move j s q).2 j = s (q.2 j) := by simp [move]

theorem move_away {j k : L} (h : k ≠ j) (s : ℕ → ℕ) (q : Index L) :
    (move j s q).2 k = q.2 k := by simp [move, Function.update_of_ne h]

theorem move_comm {j k : L} (h : j ≠ k) (s t : ℕ → ℕ) (q : Index L) :
    move k t (move j s q) = move j s (move k t q) := by
  refine Prod.ext rfl ?_
  funext l
  by_cases hj : l = j
  · subst l
    simp [move_away h]
  · by_cases hk : l = k
    · subst l
      simp [move_away h.symm]
    · simp [move_away hj, move_away hk]

def coordOp (j : L) (s : ℕ → ℕ) (a : ℕ → ℝ) : RawOp L where
  toFun u q := a (q.2 j) * u (move j s q)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem coordOp_comm {j k : L} (h : j ≠ k) (s t : ℕ → ℕ) (a b : ℕ → ℝ) :
    coordOp j s a * coordOp k t b = coordOp k t b * coordOp j s a := by
  ext u q
  change a (q.2 j) * (b ((move j s q).2 k) * u (move k t (move j s q))) =
    b (q.2 k) * (a ((move k t q).2 j) * u (move j s (move k t q)))
  rw [move_away h.symm, move_away h, move_comm h]
  ring

noncomputable def rawLower (j : L) : RawOp L :=
  coordOp j (fun n => n+1) (fun n => Real.sqrt ((n : ℝ)+1))

noncomputable def rawRaise (j : L) : RawOp L :=
  coordOp j (fun n => n-1) (fun n => Real.sqrt (n : ℝ))

@[simp] theorem rawLower_at (j : L) (u : Raw L) (q : Index L) :
    rawLower j u q = lower j u q := rfl

@[simp] theorem rawRaise_at (j : L) (u : Raw L) (q : Index L) :
    rawRaise j u q = raise j u q := by
  by_cases hq : 0 < q.2 j
  · exact (if_pos hq).symm
  · have hz : q.2 j = 0 := by omega
    change Real.sqrt (q.2 j : ℝ) * u (down j q) = _
    simp [hz, raise]

def rawX : RawOp L where
  toFun u q := u (flipEquiv q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawDiag (a : Index L → ℝ) : RawOp L where
  toFun u q := a q * u q
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

noncomputable def rawZ : RawOp L := rawDiag spinSign

theorem rawZ_comm_coord (j : L) (s : ℕ → ℕ) (a : ℕ → ℝ) :
    rawZ * coordOp j s a = coordOp j s a * rawZ := by
  ext u q
  change spinSign q * (a (q.2 j) * u (move j s q)) =
    a (q.2 j) * (spinSign (move j s q) * u (move j s q))
  have h : spinSign (move j s q) = spinSign q := rfl
  rw [h]
  ring

theorem rawX_comm_coord (j : L) (s : ℕ → ℕ) (a : ℕ → ℝ) :
    rawX * coordOp j s a = coordOp j s a * rawX := by
  ext u q
  rfl

def bracket {L : Type*} (A B : RawOp L) : RawOp L := A * B - B * A

omit [DecidableEq L] in
theorem bracket_add_left (A B C : RawOp L) :
    bracket (A+B) C = bracket A C + bracket B C := by
  unfold bracket
  noncomm_ring

omit [DecidableEq L] in
theorem bracket_add_right (A B C : RawOp L) :
    bracket A (B+C) = bracket A B + bracket A C := by
  unfold bracket
  noncomm_ring

omit [DecidableEq L] in
theorem bracket_sub_right (A B C : RawOp L) :
    bracket A (B-C) = bracket A B - bracket A C := by
  simp only [bracket, mul_sub, sub_mul]
  abel

omit [DecidableEq L] in
theorem bracket_mul_left (A B C : RawOp L) :
    bracket (A*B) C = A * bracket B C + bracket A C * B := by
  simp only [bracket, mul_sub, sub_mul, mul_assoc]
  abel

omit [DecidableEq L] in
theorem bracket_smul_left (A B : RawOp L) (r : ℝ) :
    bracket (r • A) B = r • bracket A B := by
  simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

omit [DecidableEq L] in
theorem bracket_smul_right (A B : RawOp L) (r : ℝ) :
    bracket A (r • B) = r • bracket A B := by
  simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

noncomputable def bracketLeft (B : RawOp L) : RawOp L →ₗ[ℝ] RawOp L where
  toFun A := bracket A B
  map_add' A C := bracket_add_left A C B
  map_smul' r A := bracket_smul_left A B r

theorem raw_ccr_exact (j : L) : bracket (rawLower j) (rawRaise j) = 1 := by
  ext u q
  change rawLower j (rawRaise j u) q - rawRaise j (rawLower j u) q = u q
  rw [rawLower_at, rawRaise_at, show rawRaise j u = raise j u from funext (rawRaise_at j u),
    show rawLower j u = lower j u from funext (rawLower_at j u)]
  exact canonical_commutator j u q

noncomputable def rawSum (j : L) : RawOp L := rawRaise j + rawLower j
noncomputable def rawDifference (j : L) : RawOp L := rawRaise j - rawLower j

theorem bracket_sum_difference_same (j : L) : bracket (rawSum j) (rawDifference j) = (2 : ℝ) • (1 : RawOp L) := by
  have h : bracket (rawSum j) (rawDifference j) = (2 : ℝ) • bracket (rawLower j) (rawRaise j) := by
    simp only [rawSum, rawDifference, bracket, two_smul ℝ, add_mul, mul_add, sub_mul, mul_sub]
    abel
  rw [h, raw_ccr_exact]

theorem bracket_sum_other (j k : L) (h : j ≠ k) :
    bracket (rawSum j) (rawSum k) = 0 ∧
      bracket (rawSum j) (rawDifference k) = 0 := by
  have hh₁ : rawRaise j * rawRaise k = rawRaise k * rawRaise j := coordOp_comm h _ _ _ _
  have hh₂ : rawLower j * rawRaise k = rawRaise k * rawLower j := coordOp_comm h _ _ _ _
  have hh₃ : rawRaise j * rawLower k = rawLower k * rawRaise j := coordOp_comm h _ _ _ _
  have hh₄ : rawLower j * rawLower k = rawLower k * rawLower j := coordOp_comm h _ _ _ _
  constructor
  · simp only [bracket, rawSum, mul_add, add_mul, hh₁, hh₂, hh₃, hh₄]
    abel
  · simp only [bracket, rawSum, rawDifference, add_mul, mul_sub, sub_mul, mul_add, hh₁, hh₂, hh₃, hh₄]
    abel

variable [Fintype L]

theorem bath_bracket_rawLower (Ω : L → ℝ) (j : L) :
    bracket (rawDiag (energy Ω)) (rawLower j) = (-Ω j) • rawLower j := by
  ext u q
  change energy Ω q * rawLower j u q - rawLower j (rawDiag (energy Ω) u) q =
    (-Ω j) * rawLower j u q
  simp only [rawLower_at, lower]
  change energy Ω q * (Real.sqrt ((q.2 j : ℝ) + 1) * u (up j q)) -
    Real.sqrt ((q.2 j : ℝ) + 1) * (energy Ω (up j q) * u (up j q)) = _
  rw [energy_up]
  ring

theorem bath_bracket_rawRaise (Ω : L → ℝ) (j : L) :
    bracket (rawDiag (energy Ω)) (rawRaise j) = (Ω j) • rawRaise j := by
  ext u q
  change energy Ω q * rawRaise j u q - rawRaise j (rawDiag (energy Ω) u) q =
    Ω j * rawRaise j u q
  by_cases hq : 0 < q.2 j
  · simp only [rawRaise_at, raise, if_pos hq]
    change energy Ω q * (Real.sqrt (q.2 j : ℝ) * u (down j q)) -
      Real.sqrt (q.2 j : ℝ) * (energy Ω (down j q) * u (down j q)) = _
    rw [energy_down Ω q j hq]
    ring
  · simp [raise, hq]

end SKFock

#print axioms SKFock.raw_ccr_exact
#print axioms SKFock.bracket_sum_difference_same
#print axioms SKFock.bracket_sum_other
#print axioms SKFock.bath_bracket_rawLower
#print axioms SKFock.bath_bracket_rawRaise
