import IU1077Rotation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

section Numbering
variable {α : Type} {n : ℕ} (s : Equiv.Perm α) (c : Fin n → α)
  (step : ∀ i, s (c i) = c (cyclicNext i))
include step

/-- Read successive entries starting at position zero. -/
theorem cycle_index (hn : 0 < n) (i : Fin n) :
    (s ^ i.val) (c ⟨0,hn⟩) = c i := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    change (s ^ (i+1)) (c ⟨0,hn⟩) = c ⟨i+1,hi⟩
    have ei : (s ^ i) (c ⟨0,hn⟩) = c ⟨i,by omega⟩ := ih (by omega)
    rw [pow_succ',Equiv.Perm.mul_apply,ei,step]
    apply congrArg c
    apply Fin.ext
    exact ite_eq_left hi

theorem cycle_class [Finite α] (i : Fin n) (b : α) :
    s.SameCycle (c i) b ↔ ∃ j, b = c j := by
  constructor
  · intro h
    obtain ⟨m,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction m with
    | zero => exact ⟨i,rfl⟩
    | succ m ih =>
      obtain ⟨j,e⟩ := ih
      exact ⟨cyclicNext j, by rw [pow_succ',Equiv.Perm.mul_apply,e,step]⟩
  rintro ⟨j,rfl⟩
  have hn := Nat.zero_lt_of_lt i.isLt
  rw [← cycle_index s c step hn i,← cycle_index s c step hn j]
  exact Equiv.Perm.SameCycle.rfl.pow_left.pow_right

/-- Exact period at every entry, also when the numbered list has length one. -/
theorem cycle_least (inj : Function.Injective c) (i : Fin n) :
    (s ^ n) (c i) = c i ∧ ∀ m : ℕ, 0 < m → m < n → (s ^ m) (c i) ≠ c i := by
  have hn := Nat.zero_lt_of_lt i.isLt
  let z : Fin n := ⟨0,hn⟩
  have shift (m : ℕ) : (s ^ m) (c i) = c i ↔ (s ^ m) (c z) = c z := by
    have e : (s ^ i.val) (c z) = c i := cycle_index s c step hn i
    rw [← e,← Equiv.Perm.mul_apply,← pow_add, Nat.add_comm m, pow_add,
      Equiv.Perm.mul_apply, (s ^ i.val).injective.eq_iff]
  constructor
  · apply (shift n).mpr
    let t : Fin n := ⟨n-1,by omega⟩
    have last : cyclicNext t = z := by
      apply Fin.ext
      simp only [cyclicNext,t,z]
      split <;> omega
    have e : (s ^ t.val) (c z) = c t := cycle_index s c step hn t
    have w : (s ^ (t.val+1)) (c z) = c z := by
      rw [pow_succ',Equiv.Perm.mul_apply,e,step,last]
    rwa [show t.val+1 = n by dsimp [t]; omega] at w
  intro m hm hm' e
  have h := (shift m).mp e
  have k : (s ^ m) (c z) = c ⟨m,hm'⟩ := cycle_index s c step hn ⟨m,hm'⟩
  have bad : m = 0 := congrArg Fin.val (inj (k.symm.trans h))
  omega
end Numbering

def onRim (u : D.Face) (j : Fin 3) : D.Address := .inl (u,j)

theorem onRim_step (u : D.Face) (j : Fin 3) :
    D.sigma (D.onRim u j) = D.onRim u (cyclicNext j) := by
  fin_cases j <;> rfl

theorem triangle_power (u : D.Face) (j : Fin 3) :
    (D.sigma ^ j.val) (.inl (u,0)) = .inl (u,j) :=
  cycle_index D.sigma (D.onRim u) (D.onRim_step u) (by decide) j

theorem triangle_class (u : D.Face) (j : Fin 3) (b : D.Address) :
    D.sigma.SameCycle (.inl (u,j)) b ↔ ∃ k : Fin 3, b = .inl (u,k) :=
  cycle_class D.sigma (D.onRim u) (D.onRim_step u) j b

theorem triangle_least (u : D.Face) (j : Fin 3) :
    (D.sigma ^ (3 : ℕ)) (.inl (u,j)) = .inl (u,j) ∧
    ∀ m : ℕ, 0 < m → m < 3 → (D.sigma ^ m) (.inl (u,j)) ≠ .inl (u,j) :=
  cycle_least D.sigma (D.onRim u) (D.onRim_step u)
    (fun _ _ e => congrArg Prod.snd (Sum.inl.inj e)) j

/-- Enumerate the exterior in the same order as the reversed perimeter
in the original layout. The address itself stores the forward index. -/
def onExterior (i : Fin D.perimeter.length) : D.Address := .inr i.rev

theorem onExterior_step (i : Fin D.perimeter.length) :
    D.sigma (D.onExterior i) = D.onExterior (cyclicNext i) :=
  congrArg Sum.inr (prev_rev i)

theorem exterior_power (hn : 0 < D.perimeter.length) (i : Fin D.perimeter.length) :
    (D.sigma ^ i.val) (.inr (Fin.rev ⟨0,hn⟩)) = .inr i.rev :=
  cycle_index D.sigma D.onExterior D.onExterior_step hn i

theorem exterior_class (k : Fin D.perimeter.length) (b : D.Address) :
    D.sigma.SameCycle (.inr k) b ↔ ∃ j, b = .inr j := by
  have e := cycle_class D.sigma D.onExterior D.onExterior_step k.rev b
  simp only [onExterior,Fin.rev_rev] at e
  rw [e]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.rev,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨j.rev, by rw [Fin.rev_rev]⟩

theorem exterior_least (k : Fin D.perimeter.length) :
    (D.sigma ^ D.perimeter.length) (.inr k) = .inr k ∧
    ∀ m : ℕ, 0 < m → m < D.perimeter.length → (D.sigma ^ m) (.inr k) ≠ .inr k := by
  have inj : Function.Injective D.onExterior := by
    intro i j he
    have eq : i.rev = j.rev := Sum.inr.inj he
    simpa only [Fin.rev_rev] using congrArg Fin.rev eq
  simpa only [onExterior,Fin.rev_rev] using
    cycle_least D.sigma D.onExterior D.onExterior_step inj k.rev

theorem exterior_wrap (hn : 0 < D.perimeter.length) :
    D.sigma (.inr ⟨0,hn⟩) = .inr ⟨D.perimeter.length-1,by omega⟩ := rfl

theorem exterior_singleton (hn : D.perimeter.length = 1) (k : Fin D.perimeter.length) :
    D.sigma (.inr k) = .inr k := by
  have e := (D.exterior_least k).1
  simpa only [show D.sigma ^ D.perimeter.length = D.sigma by
    exact (congrArg (fun m : ℕ => D.sigma ^ m) hn).trans (pow_one _)] using e

theorem empty_exterior (hn : D.perimeter.length = 0) :
    IsEmpty (Fin D.perimeter.length) ∧
    ∀ a : D.Address, ∃ u j, a = .inl (u,j) := by
  have h : IsEmpty (Fin D.perimeter.length) := ⟨fun i => by have := i.isLt; omega⟩
  refine ⟨h,?_⟩
  rintro (⟨u,j⟩|k)
  · exact ⟨u,j,rfl⟩
  exact (h.false k).elim

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
