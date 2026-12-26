import Base

/-! A vertex with three distinct neighbors gives a claw by deletion.
A chord of a simple path gives a triangle by contracting its open interval. -/

open SimpleGraph

namespace CofiniteChain

variable {V : Type*} {G : SimpleGraph V}

theorem claw_of_neighbors {x a b c : V} (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Minor claw G := by
  let f : Fin 4 → V := fun i => if i = 0 then x else if i = 1 then a else if i = 2 then b else c
  refine Minor.of_injective f ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (ha.ne hij).elim
      | exact (hb.ne hij).elim
      | exact (hc.ne hij).elim
      | exact (hab hij).elim
      | exact (hac hij).elim
      | exact (hbc hij).elim
      | exact (ha.ne' hij).elim
      | exact (hb.ne' hij).elim
      | exact (hc.ne' hij).elim
      | exact (hab hij.symm).elim
      | exact (hac hij.symm).elim
      | exact (hbc hij.symm).elim
  · intro i j hij
    change i ≠ j ∧ (i = 0 ∨ j = 0) at hij
    rcases hij with ⟨hne, rfl | rfl⟩
    · fin_cases j <;> first | exact (hne rfl).elim | exact ha | exact hb | exact hc
    · fin_cases i <;> first | exact (hne rfl).elim | exact ha.symm | exact hb.symm | exact hc.symm

variable {k : ℕ} {f : Fin (k+1) → V}

private def middle (f : Fin (k+1) → V) (i j : Fin (k+1)) : Set V :=
  {x | ∃ t : Fin (k+1), i.val < t.val ∧ t.val < j.val ∧ f t = x}

private lemma middle_connected
    (hstep : ∀ ⦃i j : Fin (k+1)⦄, i.val + 1 = j.val → G.Adj (f i) (f j))
    {i j : Fin (k+1)} (hgap : i.val + 1 < j.val) :
    (G.induce (middle f i j)).Connected := by
  let v (t : ℕ) (hl : i.val + 1 ≤ t) (hu : t < j.val) : middle f i j :=
    ⟨f ⟨t, by omega⟩, ⟨⟨t, by omega⟩, hl, hu, rfl⟩⟩
  let root := v (i.val + 1) le_rfl hgap
  have reach : ∀ (t : ℕ) (hl : i.val + 1 ≤ t) (hu : t < j.val),
      (G.induce (middle f i j)).Reachable root (v t hl hu) := by
    intro t hl
    induction t, hl using Nat.le_induction with
    | base => intro; exact .rfl
    | succ t hl ih =>
      intro hu
      refine (ih (by omega)).trans (Adj.reachable ?_)
      exact hstep (i := ⟨t, by omega⟩) (j := ⟨t + 1, by omega⟩) rfl
  refine (connected_iff_exists_forall_reachable _).mpr ⟨root, ?_⟩
  rintro ⟨_, t, hl, hu, rfl⟩
  exact reach t.val hl hu

theorem triangle_of_chord (hinj : Function.Injective f)
    (hstep : ∀ ⦃i j : Fin (k+1)⦄, i.val + 1 = j.val → G.Adj (f i) (f j))
    {i j : Fin (k+1)} (hgap : i.val + 1 < j.val) (h : G.Adj (f i) (f j)) :
    Minor triangle G := by
  let s := middle f i j
  let S : Fin 3 → Set V := fun a => if a = 0 then {f i} else if a = 1 then s else {f j}
  have d01 : Disjoint ({f i} : Set V) s := by
    apply Set.disjoint_singleton_left.mpr
    rintro ⟨t, hl, _, he⟩
    exact (ne_of_lt hl) (congrArg Fin.val (hinj he).symm)
  have d12 : Disjoint s ({f j} : Set V) := by
    apply Set.disjoint_singleton_right.mpr
    rintro ⟨t, _, hu, he⟩
    exact (ne_of_lt hu) (congrArg Fin.val (hinj he))
  have d02 := Set.disjoint_singleton.mpr h.ne
  refine ⟨S, ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    · exact Connected.of_subsingleton (G := G.induce {f i})
    · exact middle_connected hstep hgap
    · exact Connected.of_subsingleton (G := G.induce {f j})
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact (hab rfl).elim
      | exact d01
      | exact d12
      | exact d02
      | exact d01.symm
      | exact d12.symm
      | exact d02.symm
  · let l : Fin (k+1) := ⟨i.val + 1, by omega⟩
    let r : Fin (k+1) := ⟨j.val - 1, by omega⟩
    have hl : f l ∈ s := ⟨l, Nat.lt_succ_self _, hgap, rfl⟩
    have hr : f r ∈ s := ⟨r, by dsimp [r]; omega, by dsimp [r]; omega, rfl⟩
    have hil : G.Adj (f i) (f l) := hstep rfl
    have hrj : G.Adj (f r) (f j) := hstep (by dsimp [r]; omega)
    intro a b hab
    have hne := hab.ne
    fin_cases a <;> fin_cases b <;>
      first
      | exact (hne rfl).elim
      | exact ⟨_, rfl, _, hl, hil⟩
      | exact ⟨_, hl, _, rfl, hil.symm⟩
      | exact ⟨_, hr, _, rfl, hrj⟩
      | exact ⟨_, rfl, _, hr, hrj.symm⟩
      | exact ⟨_, rfl, _, rfl, h⟩
      | exact ⟨_, rfl, _, rfl, h.symm⟩

end CofiniteChain
