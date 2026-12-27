import NTNNestedFamily

/-! A denominator-sensitive count on the actual geometric step. The odd
divisors of the old denominator are retained, regardless of how ell was selected. -/
noncomputable section
namespace ToralAbC.Nested.Budget

abbrev prime (n : ℕ) := Scale.p (n+1)
def columns (n A : ℕ) := 2^A * prime n ^ 2
def total (n : ℕ) (a : Angle) (A : ℕ) := Twist.blocks n a.q * columns n A
def multiplicity (n : ℕ) (a : Angle) (b A : ℕ) := 2^(n+2+A-b) * a.q * prime n ^ 2

structure Certificate (n b A s c : ℕ) : Prop where
  alphabet : s = 2^b
  enough : 2*b ≤ A
  exactCols : c = columns n A

theorem columns_pos (n A : ℕ) : 0 < columns n A :=
  Nat.mul_pos (pow_pos (by decide) _) (pow_pos (Scale.p_pos _) _)

theorem column_square {n b A s c : ℕ} (h : Certificate n b A s c) : s^2 ∣ c := by
  rw [h.alphabet,h.exactCols,columns,← pow_mul,mul_comm b 2]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ h.enough) _

theorem cancel_rows {n b A s c : ℕ} (h : Certificate n b A s c) (a : Angle) :
    Twist.blocks n a.q * c = s * multiplicity n a b A := by
  have := h.enough
  rw [Twist.blocks,h.alphabet,h.exactCols,columns,multiplicity,
    show 2^b*(2^(n+2+A-b)*a.q*prime n^2) =
      2^b*2^(n+2+A-b)*a.q*prime n^2 by ring,
    ← pow_add, Nat.add_sub_of_le (by omega : b ≤ n+2+A), pow_add 2 (n+2) A]
  ring

theorem odd_support (n : ℕ) (a : Angle) (b A : ℕ) {d : ℕ} (hd : d.Prime) (ho : d ≠ 2) :
    d ∣ multiplicity n a b A ↔ d ∣ a.q ∨ d = prime n := by
  have no {k : ℕ} (h : d ∣ 2^k) : False :=
    ho ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h))
  rw [multiplicity,hd.dvd_mul,hd.dvd_mul]
  constructor
  · rintro ((h|h)|h)
    · exact (no h).elim
    · exact Or.inl h
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hd (Scale.p_prime _)).mp (hd.dvd_of_dvd_pow h))
  · rintro (h|rfl)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (dvd_pow_self _ (by decide))

variable {I : ℕ → Type} {n b A : ℕ} {u : Phase I n}
def MoveLaw (m : Move u) (b A : ℕ) :=
  Certificate n b A u.s.val m.c.val ∧
  u.s.val^2 ∣ m.c.val ∧
  m.k.val = total n u.a A ∧
  m.k.val / u.s.val = multiplicity n u.a b A ∧
  (∀ d : ℕ, d.Prime → d ≠ 2 → (d ∣ m.k.val / u.s.val ↔ d ∣ u.a.q ∨ d = prime n)) ∧
  (∀ l, (m.nextPhase l).a.q = total n u.a A * l.val * u.a.q^2 ∧
    (m.nextPhase l).a.q = 2^(n+2) * u.a.q^2 * (m.c.val * l.val * u.a.q))

theorem move_law (m : Move u) (h : Certificate n b A u.s.val m.c.val) : MoveLaw m b A := by
  have hk : m.k.val = total n u.a A :=
    congrArg (Twist.blocks n u.a.q * ·) h.exactCols
  have hc : m.k.val / u.s.val = multiplicity n u.a b A :=
    Nat.div_eq_of_eq_mul_right u.s.property (cancel_rows h _)
  refine ⟨h,column_square h,hk,hc,fun d hd ho => by rw [hc];exact odd_support _ _ _ _ hd ho,?_⟩
  intro l
  change m.k.val*l.val*u.a.q*u.a.q = _ ∧ m.k.val*l.val*u.a.q*u.a.q = _
  constructor
  · rw [hk];ring
  · rw [Move.k];simp only;ring

theorem word_law (W : Words I n u.a u.s) (e : Tolerances)
    (h : Certificate n b A u.s.val W.c.val) :
    MoveLaw (Instruction.move u W.instruction e) b A ∧
    (∀ w, W.instruction.Implements e w ((Instruction.move u W.instruction e).h w)) ∧
    (∀ w j x, Fintype.card {i // W.letters w (i,j) = x} = multiplicity n u.a b A) := by
  have hm := move_law (Instruction.move u W.instruction e) h
  exact ⟨hm,fun w => (W.instruction.realize e w).choose_spec,
    fun w j x => (W.uniform w j x).trans hm.2.2.2.1⟩

def Stage (B : Book Bits) (e : Tolerances) (n b A : ℕ) :=
  let R := B.path e
  let U := R.phase e n
  let W := B.entry e n
  let m := R.step e n
  MoveLaw m b A ∧
  countAt B e n = multiplicity n U.a b A ∧
  (R.phase e (n+1)).a.q = total n U.a A * (R.ell e n).val * U.a.q^2 ∧
  (∀ w, W.instruction.Implements e w (m.h w) ∧
    (∀ j x, Fintype.card {i // W.letters w (i,j) = x} = multiplicity n U.a b A) ∧
    (∀ j x, Fintype.card {i // rowLabel (s := U.s.val) (d := W.ratio.val)
       (W.instruction.perm w (i,j)) = x} = multiplicity n U.a b A))

theorem transport_count {Q Z : Type} [Fintype Q] [DecidableEq Z]
    (f g : Q → Z) (x : Z) (he : ∀ i, f i = g i) :
    Fintype.card {i // f i = x} = Fintype.card {i // g i = x} := by
  rw [funext he]

theorem stage (B : Book Bits) (e : Tolerances)
    (h : Certificate n b A (((B.path e).phase e n).s.val) (B.entry e n).c.val) :
    Stage B e n b A := by
  let R := B.path e
  have hm := move_law (R.step e n) h
  have hc : countAt B e n = multiplicity n (R.phase e n).a b A := hm.2.2.2.1
  have hw (w : Word Bits (n+1)) (j x) := (count_real B e n w j x).trans hc
  refine ⟨hm,hc,?_,?_⟩
  · change (R.phase e (n+1)).a.q = _
    rw [R.recurrence e]
    exact (hm.2.2.2.2.2 _).1
  · intro w
    refine ⟨(B.kernels e n w).1,hw w,?_⟩
    intro j x
    let W := B.entry e n
    exact (transport_count
      (fun i => rowLabel (s := (R.phase e n).s.val) (d := W.ratio.val)
        (W.instruction.perm w (i,j))) (fun i => W.letters w (i,j)) x
      (fun i => (B.kernels e n w).2 (i,j))).trans (hw w j x)

end ToralAbC.Nested.Budget
