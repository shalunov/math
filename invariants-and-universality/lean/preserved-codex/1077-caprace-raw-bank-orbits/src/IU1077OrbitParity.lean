import IU1077RawBankReach
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Reflection reverses the first p steps of a walk to its reflected start. -/
theorem reflected_cut (i : D.Occ) (p q : ℕ)
    (h : (D.J ^ (p+q)) i = D.rawMate i) :
    D.rawMate ((D.J ^ p) i) = (D.J ^ q) i := by
  rw [D.raw_forward,inv_pow,← h,pow_add,Equiv.Perm.mul_apply]
  exact Equiv.symm_apply_apply _ _

theorem no_even_reflection (i : D.Occ) (m : ℕ) :
    (D.J ^ (2*m)) i ≠ D.rawMate i := by
  intro h
  rw [two_mul] at h
  exact (D.rawMate_read _).2.2.2.2 (D.reflected_cut i m m h)

theorem odd_free_midpoint (i : D.Occ) (m : ℕ)
    (h : (D.J ^ (2*m+1)) i = D.rawMate i) :
    D.B ((D.J ^ (m+1)) i) = (D.J ^ (m+1)) i ∧ D.FreeOcc ((D.J ^ (m+1)) i) := by
  have hr := D.reflected_cut i (m+1) m (by rwa [show m+1+m = 2*m+1 by omega])
  have fixed : D.B ((D.J ^ (m+1)) i) = (D.J ^ (m+1)) i := by
    rw [← D.J_raw,hr,pow_succ',Equiv.Perm.mul_apply]
  exact ⟨fixed,(D.B_free _).mp fixed⟩

theorem reflection_parity (i : D.Occ) (k : ℕ) (h : (D.J ^ k) i = D.rawMate i) :
    ∃ m : ℕ, k = 2*m+1 ∧ D.FreeOcc ((D.J ^ (m+1)) i) := by
  let m := k / 2
  have ne : k ≠ 2*m := fun e => D.no_even_reflection i m (e ▸ h)
  have hk : k = 2*m+1 := by unfold m at *; omega
  exact ⟨m,hk,(D.odd_free_midpoint i m (hk ▸ h)).2⟩

theorem free_raw_inv {j : D.Occ} (h : D.FreeOcc j) :
    D.rawMate j = D.J⁻¹ j := by
  change D.rawMate j = D.rawMate (D.B j)
  rw [(D.B_free j).mpr h]

theorem free_reflection {i j : D.Occ} (s : D.J.SameCycle i j) (h : D.FreeOcc j) :
    D.J.SameCycle i (D.rawMate i) := by
  have atFree : D.J.SameCycle j (D.rawMate j) := by
    rw [D.free_raw_inv h]
    exact (Equiv.Perm.SameCycle.refl D.J j).symm_apply_right
  exact (s.trans atFree).trans (D.raw_cycle s).symm

theorem reflected_iff_free (i : D.Occ) :
    D.J.SameCycle i (D.rawMate i) ↔ ∃ j : D.Occ, D.J.SameCycle i j ∧ D.FreeOcc j := by
  constructor
  · intro e
    obtain ⟨k,h⟩ := e.exists_nat_pow_eq
    obtain ⟨m,_,free⟩ := D.reflection_parity i k h
    exact ⟨_,(Equiv.Perm.SameCycle.refl D.J i).pow_right,free⟩
  rintro ⟨j,s,h⟩
  exact D.free_reflection s h

/-- Literal invariance of the orbit under the actual raw mate map. -/
theorem invariant_iff_free (i : D.Occ) :
    (∀ j : D.Occ, D.J.SameCycle i (D.rawMate j) ↔ D.J.SameCycle i j) ↔
    ∃ j : D.Occ, D.J.SameCycle i j ∧ D.FreeOcc j := by
  rw [← D.reflected_iff_free]
  refine ⟨fun h => (h i).mpr .rfl,fun h j => ?_⟩
  rw [← D.raw_cycle_swap]
  exact ⟨fun e => h.trans e,fun e => h.symm.trans e⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
