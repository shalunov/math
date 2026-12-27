import IU1077ParallelStrokes
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem J_pow_stage (a : D.Address) (k : ℕ) :
    (D.J ^ k) (D.site a) = D.stage a k := by
  rw [Equiv.Perm.coe_pow]
  rfl

theorem J_pow_return (a : D.Address) :
    (D.J ^ D.returnIndex a) (D.site a) = D.site (D.pair a) :=
  (D.J_pow_stage a _).trans (D.stage_exit a)

/-- Cut off the checked first positive return. Induction now starts
at the original partner, where the frozen pairing is involutive. -/
theorem J_pow_site {a b : D.Address} (k : ℕ) (h : (D.J ^ k) (D.site a) = D.site b) :
    b = a ∨ b = D.pair a := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases hz : k = 0
    · subst k
      exact .inl (D.site_injective h.symm)
    have le : D.returnIndex a ≤ k := by
      by_contra! lt
      have e := (D.stage_early a k (Nat.pos_of_ne_zero hz) lt).2
      rw [← D.J_pow_stage,h] at e
      exact e (D.site_free b)
    have pos : 0 < D.returnIndex a := Nat.succ_pos _
    have step : (D.J ^ (k - D.returnIndex a)) (D.site (D.pair a)) = D.site b := by
      rw [← D.J_pow_return a,← Equiv.Perm.mul_apply,← pow_add,Nat.sub_add_cancel le,h]
    rcases ih (k - D.returnIndex a) (by omega) step with hb|hb
    · exact .inr hb
    exact .inl (hb.trans (D.matching.1 a))

theorem J_cycle_sites (a b : D.Address) :
    D.J.SameCycle (D.site a) (D.site b) ↔ b = a ∨ b = D.pair a := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    exact D.J_pow_site k hk
  rintro (rfl|rfl)
  · exact .rfl
  rw [← D.J_pow_return a]
  exact (Equiv.Perm.SameCycle.refl D.J _).pow_right

theorem component_sites (a b : D.Address) :
    D.site b ∈ D.rawBankComponent (D.site a) ↔ b = a ∨ b = D.pair a := by
  have e := (D.component_single_iff (D.site a)).mpr ⟨D.site a,.refl _,D.site_free a⟩
  rw [e]
  exact D.J_cycle_sites a b

theorem component_eq_of_mem {i j : D.Occ} (h : j ∈ D.rawBankComponent i) :
    D.rawBankComponent i = D.rawBankComponent j := by
  exact Set.ext fun _ => ⟨fun e => Relation.EqvGen.trans _ _ _ (.symm _ _ h) e,
    fun e => Relation.EqvGen.trans _ _ _ h e⟩

theorem two_free_sites {i : D.Occ} {a : D.Address} (h : D.site a ∈ D.rawBankComponent i) :
    D.site a ≠ D.site (D.pair a) ∧
    {j : D.Occ | j ∈ D.rawBankComponent i ∧ D.FreeOcc j} = {D.site a,D.site (D.pair a)} := by
  refine ⟨fun e => D.matching.2 a (D.site_injective e.symm),?_⟩
  rw [D.component_eq_of_mem h]
  apply Set.ext
  intro j
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hj,fj⟩
    obtain ⟨b,rfl,_⟩ := (D.free_iff_site j).mp fj
    exact ((D.component_sites a b).mp hj).imp (congrArg D.site) (congrArg D.site)
  rintro (rfl|rfl)
  · exact ⟨.refl _,D.site_free _⟩
  exact ⟨(D.component_sites _ _).mpr (.inr rfl),D.site_free _⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
