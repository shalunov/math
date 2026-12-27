import E2Columns

/-! An alternative selection rule for individual moves. This does not change
or identify the repetition count selected by Recipe.ell. -/
noncomputable section
namespace ToralAbC
namespace Move
variable {I : ℕ → Type} {n : ℕ} {u : Phase I n} (m : Move u) [∀ i, Finite (I i)]

def PowerChoice (e : Tolerances) (l : Pos) :=
  (∃ j : ℕ, l.val = 2^j) ∧ m.lower ≤ l.val ∧ m.divisor.val ∣ l.val ∧ 2^n ≤ l.val ∧
  ∀ x, Both (e.K n) (e.d n) (u.stage x) ((m.nextPhase l).stage x)

theorem select_pow2 (e : Tolerances) (hd : ∃ j : ℕ, m.divisor.val = 2^j) :
    ∃ l : Pos, m.PowerChoice e l := by
  obtain ⟨j,hj⟩ := hd
  obtain ⟨N,hN⟩ := finite_threshold u.a (fun w => u.H (prev w)) m.h m.commutes m.k
    (e.K n) (e.dpos n)
  let z := n + j + m.lower + N
  let l : Pos := ⟨2^z,pow_pos (by decide) _⟩
  have hl : z < l.val := Nat.lt_two_pow_self
  have hb : m.lower ≤ l.val ∧ N ≤ l.val := by unfold z at hl;omega
  refine ⟨l,⟨z,rfl⟩,hb.1,?_,?_,fun x => hN l hb.2 (cut x (n+1))⟩
  · rw [hj];exact pow_dvd_pow _ (show j ≤ z by unfold z;omega)
  · exact Nat.pow_le_pow_right (by decide) (show n ≤ z by unfold z;omega)

def dyadic (e : Tolerances) (hd : ∃ j : ℕ, m.divisor.val = 2^j) : Pos :=
  (m.select_pow2 e hd).choose

theorem dyadic_spec (e : Tolerances) (hd : ∃ j : ℕ, m.divisor.val = 2^j) :
    m.PowerChoice e (m.dyadic e hd) := (m.select_pow2 e hd).choose_spec

end Move
namespace Nested.Budget
variable {I : ℕ → Type} [∀ i, Finite (I i)] {n : ℕ} {u : Phase I n}

omit [∀ i, Finite (I i)] in
theorem odd_step (m : Move u) {b A : ℕ} (hc : Certificate n b A u.s.val m.c.val)
    (l : Pos) (hl : ∃ j : ℕ, l.val = 2^j)
    {d : ℕ} (hd : d.Prime) (ho : d ≠ 2) :
    d ∣ (m.nextPhase l).a.q ↔ d ∣ u.a.q ∨ d = prime n := by
  have hq := ((move_law m hc).2.2.2.2.2 l).1
  obtain ⟨j,hj⟩ := hl
  have no (k : ℕ) : ¬d ∣ 2^k :=
    fun h => ho ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h))
  have sq (t : ℕ) : d ∣ t^2 ↔ d ∣ t :=
    ⟨hd.dvd_of_dvd_pow,fun h => h.trans (dvd_pow_self _ (by decide))⟩
  rw [hq,hj,total,Twist.blocks,columns]
  simp only [hd.dvd_mul,sq,no,Nat.prime_dvd_prime_iff_eq hd (Scale.p_prime (n+1)),prime]
  tauto

/-- The support recurrence is restricted to finite traces actually built
with dyadic and nextPhase, starting at denominator one. -/
inductive Trace (e : Tolerances) : {n : ℕ} → Phase I n → Prop where
  | start (u : Phase I 0) (hq : u.a.q = 1) : Trace e u
  | advance {n b A : ℕ} {u : Phase I n} (prev : Trace e u) (m : Move u)
      (hc : Certificate n b A u.s.val m.c.val)
      (hd : ∃ j : ℕ, m.divisor.val = 2^j) :
      Trace e (m.nextPhase (m.dyadic e hd))

theorem trace_support {e : Tolerances} (ht : Trace e u) {d : ℕ} (hd : d.Prime) (ho : d ≠ 2) :
    d ∣ u.a.q ↔ ∃ i < n, d = prime i := by
  induction ht with
  | start u hq => simp [hq,hd.not_dvd_one]
  | @advance n b A u _ m hc hdiv ih =>
    rw [odd_step m hc _ (m.dyadic_spec _ hdiv).1 hd ho,ih]
    constructor
    · rintro (⟨i,hi,he⟩|he)
      · exact ⟨i,by omega,he⟩
      · exact ⟨n,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact Or.inl ⟨i,h,he⟩
      · exact Or.inr he

end Nested.Budget
end ToralAbC
