import IUYuOrbit

open Set MeasureTheory Function
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.Chapter8.YuRawCone8114

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
variable {E : X → X → Prop}

/-- Complete a Borel partial matching by fixing points outside its domain. -/
private theorem completeMatching (he : Equivalence E)
    (A : Set (X × X)) (hm : MeasurableSet A) (hi : InjOn Prod.fst A)
    (hs : ∀ x y, (x, y) ∈ A → (y, x) ∈ A)
    (hr : ∀ x y, (x, y) ∈ A → E x y) :
    ∃ f : X → X, Measurable f ∧ Involutive f ∧ (∀ x, E x (f x)) ∧
      ∀ x y, (x, y) ∈ A → f x = y := by
  classical
  let f : X → X := fun x => if h : ∃ y, (x, y) ∈ A then h.choose else x
  have edge (x y : X) (h : (x, y) ∈ A) : f x = y := by
    have hx : ∃ y, (x, y) ∈ A := ⟨y, h⟩
    rw [show f x = hx.choose by simp [f, hx]]
    exact congrArg Prod.snd (hi hx.choose_spec h rfl)
  have fixed (x : X) (hx : ¬ ∃ y, (x, y) ∈ A) : f x = x := by simp [f, hx]
  refine ⟨f, ?_, ?_, ?_, edge⟩
  · intro B hB
    have eq : f ⁻¹' B = Prod.fst '' (A ∩ (Prod.snd ⁻¹' B)) ∪ (B \ Prod.fst '' A) := by
      ext x
      constructor
      · intro hx
        change f x ∈ B at hx
        by_cases h : ∃ y, (x, y) ∈ A
        · obtain ⟨y, hy⟩ := h
          rw [edge x y hy] at hx
          exact Or.inl ⟨(x, y), ⟨hy, hx⟩, rfl⟩
        · rw [fixed x h] at hx
          refine Or.inr ⟨hx, ?_⟩
          rintro ⟨⟨u, v⟩, hv, rfl⟩
          exact h ⟨v, hv⟩
      · rintro (⟨⟨u, v⟩, ⟨huv, hv⟩, rfl⟩ | ⟨hx, hn⟩)
        · change f u ∈ B
          rw [edge u v huv]
          exact hv
        · change f x ∈ B
          rw [fixed x (by rintro ⟨y, hy⟩; exact hn ⟨(x, y), hy, rfl⟩)]
          exact hx
    rw [eq]
    exact ((hm.inter (hB.preimage measurable_snd)).image_of_measurable_injOn
      measurable_fst (hi.mono inter_subset_left)).union
      (hB.diff (hm.image_of_measurable_injOn measurable_fst hi))
  · intro x
    by_cases hx : ∃ y, (x, y) ∈ A
    · obtain ⟨y, hy⟩ := hx
      rw [edge x y hy, edge y x (hs x y hy)]
    rw [fixed x hx, fixed x hx]
  · intro x
    by_cases hx : ∃ y, (x, y) ∈ A
    · obtain ⟨y, hy⟩ := hx
      rw [edge x y hy]
      exact hr x y hy
    rw [fixed x hx]
    exact he.refl x

/-- Two injective graph indices specify the two directions. A separating set
orients the edge so its two ends lie in disjoint Borel sets. -/
private theorem orientMatching (he : Equivalence E)
    (G : ℕ → Set (X × X)) (hm : ∀ n, MeasurableSet (G n))
    (hi : ∀ n, InjOn Prod.fst (G n)) (hu : ⋃ n, G n = {p : X × X | E p.1 p.2})
    (i j : ℕ) (S : Set X) (hS : MeasurableSet S) :
    ∃ f : X → X, Measurable f ∧ Involutive f ∧ (∀ x, E x (f x)) ∧
      ∀ x y, (x, y) ∈ G i → (y, x) ∈ G j → x ∈ S → y ∉ S → f x = y := by
  let M := (G i ∩ Prod.swap ⁻¹' G j) ∩ (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' Sᶜ)
  let A := M ∪ Prod.swap ⁻¹' M
  have mM : MeasurableSet M := ((hm i).inter ((hm j).preimage measurable_swap)).inter
    ((hS.preimage measurable_fst).inter (hS.compl.preimage measurable_snd))
  have mA : MeasurableSet A := mM.union (mM.preimage measurable_swap)
  have inj : InjOn Prod.fst A := by
    rintro ⟨x, y⟩ hx ⟨u, v⟩ hu heq
    change x = u at heq
    subst u
    rcases hx with hx | hx <;> rcases hu with hu | hu
    · exact hi i hx.1.1 hu.1.1 rfl
    · exact (hu.2.2 hx.2.1).elim
    · exact (hx.2.2 hu.2.1).elim
    · exact hi j hx.1.2 hu.1.2 rfl
  have sym (x y : X) (h : (x, y) ∈ A) : (y, x) ∈ A := Or.symm h
  have inside (x y : X) (h : (x, y) ∈ A) : E x y := by
    change (x, y) ∈ {p : X × X | E p.1 p.2}
    rw [← hu, mem_iUnion]
    rcases h with h | h
    · exact ⟨i, h.1.1⟩
    · exact ⟨j, h.1.2⟩
  obtain ⟨f, mf, inv, ef, edge⟩ := completeMatching he A mA inj sym inside
  exact ⟨f, mf, inv, ef, fun x y hxy hyx hx hy =>
    edge x y (Or.inl ⟨⟨hxy, hyx⟩, hx, hy⟩)⟩

/-- A sequence of Borel involutions whose graphs cover precisely the given
countable Borel equivalence relation, including the diagonal at index zero. -/
theorem borelInvolutions (he : Equivalence E)
    (hm : MeasurableSet {p : X × X | E p.1 p.2})
    (hc : ∀ x, {y | E x y}.Countable) :
    ∃ T : ℕ → X → X, (∀ n, Measurable (T n)) ∧ (∀ n, Involutive (T n)) ∧
      ∀ x y, E x y ↔ ∃ n, T n x = y := by
  obtain ⟨G, mg, ig, _, ug⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections hm hc
  let code := MeasurableSpace.mapNatBool X
  let S (k : ℕ) (b : Bool) := {x : X | code x k = b}
  have ms (k : ℕ) (b : Bool) : MeasurableSet (S k b) :=
    (measurableSet_singleton b).preimage
      ((measurable_pi_apply k).comp (MeasurableSpace.measurable_mapNatBool X))
  choose f mf inv ef edge using
    (fun i j k b => orientMatching he G mg ig ug i j (S k b) (ms k b))
  obtain ⟨idx, surj⟩ := exists_surjective_nat (ℕ × ℕ × ℕ × Bool)
  let T : ℕ → X → X
    | 0 => id
    | n + 1 => f (idx n).1 (idx n).2.1 (idx n).2.2.1 (idx n).2.2.2
  refine ⟨T, ?_, ?_, ?_⟩
  · rintro (_ | n)
    · exact measurable_id
    exact mf _ _ _ _
  · rintro (_ | n)
    · exact fun _ => rfl
    exact inv _ _ _ _
  · intro x y
    constructor
    · intro hxy
      by_cases h : x = y
      · exact ⟨0, h⟩
      have sep : ∃ k, code x k ≠ code y k := by
        by_contra! hn
        exact h (MeasurableSpace.injective_mapNatBool X (funext hn))
      obtain ⟨k, hk⟩ := sep
      have cover (a b : X) (hab : E a b) : ∃ i, (a, b) ∈ G i := by
        rw [← mem_iUnion, ug]
        exact hab
      obtain ⟨i, hi⟩ := cover x y hxy
      obtain ⟨j, hj⟩ := cover y x (he.symm hxy)
      obtain ⟨n, hn⟩ := surj (i, j, k, code x k)
      refine ⟨n+1, ?_⟩
      change f (idx n).1 (idx n).2.1 (idx n).2.2.1 (idx n).2.2.2 x = y
      rw [hn]
      exact edge i j k (code x k) x y hi hj rfl (Ne.symm hk)
    · rintro ⟨(_ | n), rfl⟩
      · exact he.refl x
      exact ef _ _ _ _ x

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitWord_cover {T : ℕ → X → X} (he : Equivalence E)
    (hT : ∀ x y, E x y ↔ ∃ n, T n x = y) (x y : X) :
    E x y ↔ ∃ w, OrbitWord.act T w x = y := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := (hT x y).mp h
    exact ⟨OrbitWord.cons n 0, by
      rw [OrbitWord.act_cons, OrbitWord.mapHead_zero, OrbitWord.act_zero]⟩
  rintro ⟨w, rfl⟩
  induction hw : OrbitWord.len w using Nat.strong_induction_on generalizing w x with
  | h k ih =>
    rcases OrbitWord.cases_word w with rfl | ⟨i, j, rfl⟩
    · rw [OrbitWord.act_zero]
      exact he.refl x
    rw [OrbitWord.act_cons]
    refine he.trans ((hT x (T i x)).mpr ⟨i, rfl⟩) (ih _ ?_ _ _ rfl)
    rw [OrbitWord.len_mapHead, ← hw, OrbitWord.len_cons]
    exact Nat.lt_succ_self _

theorem orbitTape_cover (he : Equivalence E)
    (hm : MeasurableSet {p : X × X | E p.1 p.2})
    (hc : ∀ x, {y | E x y}.Countable)
    {h : X → Tape} (hh : Measurable h) :
    ∃ H : X → Tape, Measurable H ∧ (∀ x, physicalTapeReducesTo (h x) (H x)) ∧
      ∀ x y, E x y → actualTapeDegreeSame (H x) (H y) := by
  obtain ⟨T, mt, inv, ht⟩ := borelInvolutions he hm hc
  refine ⟨orbitTape T h, orbitTape_measurable mt hh, orbitTape_extract T h, ?_⟩
  intro x y hxy
  obtain ⟨n, rfl⟩ := (ht x y).mp hxy
  exact orbitTape_degree inv h n x

open OrbitWord

omit [MeasurableSpace X] [StandardBorelSpace X] in
/-- For each fixed word, the change of row address is a permutation with
both directions total recursive even relative to the empty oracle set. -/
theorem orbitWord_permutation {T : ℕ → X → X} (hi : ∀ n, Involutive (T n)) (v : ℕ) :
    ∃ p : Equiv.Perm ℕ, (∀ O, ActualTotalRecursiveIn O p) ∧
      (∀ O, ActualTotalRecursiveIn O p.symm) ∧
      ∀ w x, act T w (act T v x) = act T (p w) x := by
  induction hv : len v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    rcases cases_word v with rfl | ⟨i, j, rfl⟩
    · exact ⟨Equiv.refl _, fun _ => ActualTotalRecursiveIn.id,
        fun _ => ActualTotalRecursiveIn.id, fun w x => by rw [act_zero]; rfl⟩
    have lt : len (mapHead (skip i) j) < k := by
      rw [len_mapHead, ← hv, len_cons]
      exact Nat.lt_succ_self _
    obtain ⟨p, hp, hq, hact⟩ := ih _ lt _ rfl
    let s : Equiv.Perm ℕ := ⟨shift i, shift i, shift_involutive i, shift_involutive i⟩
    refine ⟨p.trans s, fun O => ActualTotalRecursiveIn.comp (f:=shift i) (g:=p) (shift_recursive i) (hp O),
      fun O => ActualTotalRecursiveIn.comp (f:=p.symm) (g:=shift i) (hq O) (shift_recursive i), ?_⟩
    intro w x
    change act T w (act T (cons i j) x) = act T (shift i (p w)) x
    rw [act_cons, hact, act_shift hi]

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitTape_permutation {T : ℕ → X → X} (hi : ∀ n, Involutive (T n)) (v : ℕ) :
    ∃ p : Equiv.Perm ℕ, (∀ O, ActualTotalRecursiveIn O p) ∧
      (∀ O, ActualTotalRecursiveIn O p.symm) ∧
      ∀ (h : X → Tape) x w b,
        orbitTape T h (act T v x) (Nat.pair w b) = orbitTape T h x (Nat.pair (p w) b) := by
  obtain ⟨p, hp, hq, he⟩ := orbitWord_permutation hi v
  refine ⟨p, hp, hq, ?_⟩
  intro h x w b
  rw [orbitTape_at, orbitTape_at, he]

end InvariantsUniversality.Chapter8.YuRawCone8114
