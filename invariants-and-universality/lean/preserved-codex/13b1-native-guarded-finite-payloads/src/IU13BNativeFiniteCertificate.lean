import Mathlib.Data.Nat.Basic

namespace IU13B1.NativeFiniteCertificate

universe u

/-- A stage observes finitely many numbered slots: entries beyond its
    recorded numerical bound are absent. Observed entries cannot change. -/
structure Trace (A : Type u) where
  read : Nat → Nat → Option A
  bound : Nat → Nat
  finite : ∀ n i, bound n ≤ i → read n i = none
  keep : ∀ n i a, read n i = some a → read (n+1) i = some a

variable {A : Type u} (t : Trace A)

theorem Trace.keep_le {n m i : Nat} {a : A} (hnm : n ≤ m)
    (h : t.read n i = some a) : t.read m i = some a := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact t.keep _ _ _ ih

/-- Every slot is eventually recorded. This is not automatic from
    the existence of infinitely many clock transitions. -/
def Trace.Complete := ∀ i, ∃ n a, t.read n i = some a

/-- A write advances to the next required slot; a pass preserves the
    write count. Every slot strictly below that count has been stored. -/
structure Progress where
  writes : Nat → Nat
  zero : writes 0 = 0
  step : ∀ n, writes (n+1) = writes n ∨
    (writes (n+1) = writes n + 1 ∧ ∃ a, t.read (n+1) (writes n) = some a)
  frequent : ∀ n, ∃ m, n ≤ m ∧ writes n < writes m

theorem Progress.covered (p : Progress t) (n i : Nat) (hi : i < p.writes n) :
    ∃ a, t.read n i = some a := by
  induction n with
  | zero => simp [p.zero] at hi
  | succ n ih =>
    rcases p.step n with hp | ⟨hp, ha⟩
    · rw [hp] at hi
      obtain ⟨a,h⟩ := ih hi
      exact ⟨a,t.keep n i a h⟩
    · by_cases h : i < p.writes n
      · obtain ⟨a,he⟩ := ih h
        exact ⟨a,t.keep n i a he⟩
      · have eq : i = p.writes n := Nat.le_antisymm (Nat.le_of_lt_succ (by simpa only [hp] using hi))
          (Nat.le_of_not_gt h)
        simpa only [eq] using ha

theorem Progress.unbounded (p : Progress t) (i : Nat) : ∃ n, i ≤ p.writes n := by
  induction i with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,_,hm⟩ := p.frequent n
    exact ⟨m,Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hn hm)⟩

theorem Progress.complete (p : Progress t) : t.Complete := by
  intro i
  obtain ⟨n,hn⟩ := Progress.unbounded t p (i+1)
  obtain ⟨a,ha⟩ := Progress.covered t p n i hn
  exact ⟨n,a,ha⟩

noncomputable def Trace.decoded (c : t.Complete) (i : Nat) : A :=
  Classical.choose (Classical.choose_spec (c i))

theorem Trace.decoded_at (c : t.Complete) {n i : Nat} {a : A}
    (h : t.read n i = some a) : t.decoded c i = a := by
  let m := Classical.choose (c i)
  have hm : t.read m i = some (t.decoded c i) :=
    Classical.choose_spec (Classical.choose_spec (c i))
  have h1 := t.keep_le (Nat.le_max_left n m) h
  have h2 := t.keep_le (Nat.le_max_right n m) hm
  exact Option.some.inj (h2.symm.trans h1)

/-- An arbitrary finite demand, indexed by a list of visible slots,
    can be checked at one stage with no change in its eventual values. -/
theorem finite_visible (c : t.Complete) (is : List Nat) :
    ∃ n, ∀ i ∈ is, t.read n i = some (t.decoded c i) := by
  induction is with
  | nil => exact ⟨0, by simp⟩
  | cons i is ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,a,ha⟩ := c i
    refine ⟨max n m,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [t.decoded_at c ha]
      exact t.keep_le (Nat.le_max_left _ _) ha
    · exact t.keep_le (Nat.le_max_right _ _) (hm j hj)


/-- A finite certificate test depends only on the listed slots.  Its
    check may be skipped until every entry on that list is visible,
    but once visible the transition must enforce it. -/
structure LocalTest (A : Type u) where
  slots : List Nat
  accept : (Nat → Option A) → Prop
  localized : ∀ f g, (∀ i ∈ slots, f i = g i) → (accept f ↔ accept g)

def Passed (t : Trace A) (q : LocalTest A) :=
  ∀ n, (∀ i ∈ q.slots, ∃ a, t.read n i = some a) → q.accept (t.read n)

theorem passed_limit (c : t.Complete) (q : LocalTest A) (h : Passed t q) :
    q.accept (fun i => some (t.decoded c i)) := by
  obtain ⟨n,hn⟩ := finite_visible t c q.slots
  exact (q.localized _ _ hn).mp (h n fun i hi => ⟨_,hn i hi⟩)

/-- A falling-rank demand is enforced as soon as both certificates
    are visible. This is the two-coordinate building block needed for
    each child comparison in the accepted bad-tree code. -/
def fallingTest (rel : A → A → Prop) (parent child : Nat) : LocalTest A where
  slots := [parent,child]
  accept f := ∀ v w, f parent = some v → f child = some w → rel w v
  localized f g h := by
    have hp := h parent (by simp)
    have hc := h child (by simp)
    simp only [hp,hc]

theorem falling_limit (c : t.Complete) (rel : A → A → Prop) (edges : Nat → Nat → Prop)
    (h : ∀ parent child, edges parent child → Passed t (fallingTest rel parent child)) :
    ∀ parent child, edges parent child → rel (t.decoded c child) (t.decoded c parent) := by
  intro parent child hEdge
  exact passed_limit t c _ (h parent child hEdge) _ _ rfl rfl

/-- Assemble all finite checks, including those whose demands arrive
    only after their witnesses become visible.  No total winning
    strategy is assumed or constructed here. -/
theorem all_tests_at_limit (p : Progress t) (test : Nat → LocalTest A)
    (h : ∀ n, Passed t (test n)) :
    ∀ n, (test n).accept (fun i => some (t.decoded (Progress.complete t p) i)) :=
  fun n => passed_limit t _ _ (h n)

end IU13B1.NativeFiniteCertificate
