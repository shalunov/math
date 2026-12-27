import IU1077ExcursionReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Recover the bank involution by taking a raw step before J. -/
theorem J_raw (i : D.Occ) : D.J (D.rawMate i) = D.B i := by
  rw [(D.J_read _).1,(D.rawMate_read i).2.2.1]

theorem B_eq_J_raw : D.B = D.J * D.rawMate := by
  apply Equiv.ext
  intro i
  exact (D.J_raw i).symm

theorem raw_J (i : D.Occ) : D.rawMate (D.J i) = D.J⁻¹ (D.rawMate i) := rfl

theorem raw_inv_J (i : D.Occ) : D.rawMate (D.J⁻¹ i) = D.J (D.rawMate i) := by
  change D.rawMate (D.rawMate (D.B i)) = _
  rw [(D.rawMate_read _).2.2.1,D.J_raw]

theorem raw_conjugates_J : D.rawMate * D.J * D.rawMate = D.J⁻¹ := by
  apply Equiv.ext
  intro i
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,D.raw_J,(D.rawMate_read i).2.2.1]

theorem raw_forward (n : ℕ) (i : D.Occ) :
    D.rawMate ((D.J ^ n) i) = (D.J⁻¹ ^ n) (D.rawMate i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,D.raw_J,ih]

theorem raw_backward (n : ℕ) (i : D.Occ) :
    D.rawMate ((D.J⁻¹ ^ n) i) = (D.J ^ n) (D.rawMate i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,D.raw_inv_J,ih]

theorem raw_iterates (n : ℕ) (i : D.Occ) :
    D.rawMate ((D.J : D.Occ → D.Occ)^[n] i) = ((D.J⁻¹ : Equiv.Perm D.Occ) : D.Occ → D.Occ)^[n] (D.rawMate i) ∧
    D.rawMate (((D.J⁻¹ : Equiv.Perm D.Occ) : D.Occ → D.Occ)^[n] i) = (D.J : D.Occ → D.Occ)^[n] (D.rawMate i) := by
  rw [← Equiv.Perm.coe_pow,← Equiv.Perm.coe_pow]
  exact ⟨D.raw_forward n i,D.raw_backward n i⟩

theorem raw_zpow (k : ℤ) (i : D.Occ) :
    D.rawMate ((D.J ^ k) i) = (D.J ^ (-k)) (D.rawMate i) := by
  cases k with
  | ofNat n =>
    change D.rawMate ((D.J ^ (n : ℤ)) i) = (D.J ^ (-(n : ℤ))) (D.rawMate i)
    rw [zpow_neg,zpow_natCast,← inv_pow]
    exact D.raw_forward n i
  | negSucc n =>
    change D.rawMate ((D.J ^ (-((n+1 : ℕ) : ℤ))) i) =
      (D.J ^ (- -((n+1 : ℕ) : ℤ))) (D.rawMate i)
    rw [neg_neg,zpow_neg,zpow_natCast,← inv_pow]
    exact D.raw_backward (n+1) i

theorem raw_cycle {i j : D.Occ} (h : D.J.SameCycle i j) :
    D.J.SameCycle (D.rawMate i) (D.rawMate j) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨-k,(D.raw_zpow k i).symm⟩

theorem raw_cycle_iff (i j : D.Occ) :
    D.J.SameCycle (D.rawMate i) (D.rawMate j) ↔ D.J.SameCycle i j := by
  refine ⟨fun h => ?_,D.raw_cycle⟩
  have e := D.raw_cycle h
  rwa [(D.rawMate_read i).2.2.1,(D.rawMate_read j).2.2.1] at e

theorem raw_cycle_swap (i j : D.Occ) :
    D.J.SameCycle (D.rawMate i) j ↔ D.J.SameCycle i (D.rawMate j) := by
  have e := D.raw_cycle_iff i (D.rawMate j)
  rwa [(D.rawMate_read j).2.2.1] at e

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
