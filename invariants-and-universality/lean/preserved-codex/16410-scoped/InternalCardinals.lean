import CohenModel

/-! The internal initial ordinals at the cutoff. -/
set_option autoImplicit false
set_option warningAsError true

namespace IU16410
universe u
variable (M : ZFCModel.{u})

theorem not_self (x : M.obj) : ¬ M.mem x x := by
  intro h
  have h' : M.mem x (M.singleton x) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have hne : M.singleton x ≠ M.empty := by
    intro e
    rw [e] at h'
    exact M.laws.empty_spec _ h'
  obtain ⟨z, hz, hd⟩ := M.laws.foundation _ hne
  have eq : z = x := ((M.laws.pair_spec _ _ _).mp hz).elim id id
  subst z
  exact hd x h h'

theorem two_lt_K : M.mem M.omegaTwo M.K := by
  have lt1 := M.laws.omegaOne_spec
  have lt2 := M.laws.omegaTwo_spec
  obtain ⟨k, f, hf, inc, ran⟩ := M.laws.K_spec
  have tr := k.1.1.1
  have zero := M.laws.infinity.1.1
  have one := M.laws.infinity.1.2 _ zero
  have two := M.laws.infinity.1.2 _ one
  have lower := lt1.1.1.1 M.omega lt1.2.1
  have es (a) : M.mem a (M.succ a) := by
    apply (M.laws.union_spec _ _).mpr
    exact ⟨M.singleton a, (M.laws.pair_spec _ _ _).mpr (.inr rfl),
      (M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  have af (a) (ha : M.mem a M.omega) :=
    ((ran (M.app f a)).mpr ⟨a, lower _ ha, rfl⟩).2
  have h01 := (inc _ _ (lower _ zero) (lower _ one)).mp (es _)
  have h12 := (inc _ _ (lower _ one) (lower _ two)).mp (es _)
  have hω : M.mem M.omega (M.app f M.one) := by
    rcases (af _ zero).2 with e | he
    · exact e ▸ h01
    · exact (af _ one).1.1.1 _ h01 _ he
  have hω1 : M.mem M.omegaOne (M.app f M.two) := by
    rcases lt1.2.2 _ (af _ one).1 hω with e | he
    · rw [e]
      exact h12
    · exact (af _ two).1.1.1 _ h12 _ he
  have top := (hf.2 _ (lower _ two)).1
  rcases lt2.2.2 _ (af _ two).1 hω1 with e | he
  · rw [e]
    exact top
  · exact tr _ top _ he

theorem one_lt_K : M.mem M.omegaOne M.K :=
  M.laws.K_spec.1.1.1.1 _ (two_lt_K M) _ M.laws.omegaTwo_spec.2.1

theorem omega_lt_K : M.mem M.omega M.K :=
  M.laws.K_spec.1.1.1.1 _ (one_lt_K M) _ M.laws.omegaOne_spec.2.1

end IU16410

#print axioms IU16410.two_lt_K
#print axioms IU16410.one_lt_K
#print axioms IU16410.omega_lt_K
