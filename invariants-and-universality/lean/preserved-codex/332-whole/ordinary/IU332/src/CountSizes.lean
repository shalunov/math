import CountDefs

/-! §3.3.2. Reading a real from component sizes in the actual induced graph. -/
namespace InvariantsUniversality.CountArity
open Set Relation
open scoped Classical

universe u

variable {A : Type u} {r : Cantor} {a : Idx r → A} {R : A → A → Prop}

/-- A finite path starting in the n-th block stays there. Conversely every
other vertex of the block is joined to the starting point by a single edge. -/
theorem component_eq_block
    (edges : ∀ i j, R (a i) (a j) ↔ i ≠ j ∧ i.1 = j.1)
    (n : ℕ) (s : Fin (width r n)) :
    component R (range a) (a ⟨n, s⟩) = range (fun t : Fin (width r n) => a ⟨n, t⟩) := by
  ext x
  constructor
  · intro h
    change ReflTransGen (fun b c => b ∈ range a ∧ c ∈ range a ∧ R b c) (a ⟨n, s⟩) x at h
    induction h with
    | refl => exact ⟨s, rfl⟩
    | tail _ step ih =>
      obtain ⟨t, rfl⟩ := ih
      obtain ⟨_, ⟨⟨m, u⟩, rfl⟩, hR⟩ := step
      have e : n = m := ((edges _ _).mp hR).2
      subst m
      exact ⟨u, rfl⟩
  · rintro ⟨t, rfl⟩
    by_cases h : s = t
    · subst t
      exact ReflTransGen.refl
    · refine ReflTransGen.single ⟨mem_range_self _, mem_range_self _, (edges _ _).mpr ⟨?_, rfl⟩⟩
      exact fun he => h (eq_of_heq (Sigma.mk.inj he).2)

/-- An actual equivalence between the finite index and the whole component. -/
noncomputable def blockEquiv (inj : Function.Injective a)
    (edges : ∀ i j, R (a i) (a j) ↔ i ≠ j ∧ i.1 = j.1)
    (n : ℕ) (s : Fin (width r n)) :
    Fin (width r n) ≃ ↥(component R (range a) (a ⟨n, s⟩)) := by
  rw [component_eq_block edges]
  exact Equiv.ofInjective (fun t : Fin (width r n) => a ⟨n, t⟩)
    (fun _ _ h => eq_of_heq (Sigma.mk.inj (inj h)).2)

private def firstVertex (r : Cantor) (n : ℕ) : Idx r :=
  ⟨n, ⟨0, by unfold width; omega⟩⟩

/-- The spectrum of finite component sizes is exactly the set of block widths. -/
theorem hasSize_iff_width (inj : Function.Injective a)
    (edges : ∀ i j, R (a i) (a j) ↔ i ≠ j ∧ i.1 = j.1) (k : ℕ) :
    HasSize R (range a) k ↔ ∃ n, width r n = k := by
  constructor
  · rintro ⟨_, ⟨⟨n, s⟩, rfl⟩, ⟨e⟩⟩
    exact ⟨n, Fin.equiv_iff_eq.mp ⟨(blockEquiv inj edges n s).trans e.symm⟩⟩
  · rintro ⟨n, rfl⟩
    exact ⟨a (firstVertex r n), mem_range_self _, ⟨blockEquiv inj edges n (firstVertex r n).2⟩⟩

/-- An even width never triggers an odd test. An odd width triggers just its own test. -/
theorem odd_width_iff (r : Cantor) (m n : ℕ) :
    width r m = 2*n+3 ↔ m = n ∧ r n = true := by
  constructor
  · unfold width
    split
    · next h =>
        intro he
        have e : m = n := by omega
        exact ⟨e, e ▸ h⟩
    · omega
  · rintro ⟨rfl, h⟩
    simp [width, h]

theorem sizes (r : Cantor) {a : Idx r → A} {R : A → A → Prop}
    (inj : Function.Injective a)
    (edges : ∀ i j, R (a i) (a j) ↔ i ≠ j ∧ i.1 = j.1) :
    (Set.range a).Countable ∧ (Set.range a).Infinite ∧ color R (Set.range a) = r := by
  have fi : Function.Injective (firstVertex r) := fun _ _ h => congrArg Sigma.fst h
  let : Infinite (Idx r) := Infinite.of_injective _ fi
  refine ⟨countable_range a, infinite_range_of_injective inj, ?_⟩
  funext n
  rw [Bool.eq_iff_iff, color_true, hasSize_iff_width inj edges]
  simp [odd_width_iff]

end InvariantsUniversality.CountArity
