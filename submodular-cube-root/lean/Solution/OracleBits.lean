import Solution.Normal

/-! ## Bit widths of the §6 separation tests

The branch comparison can involve an entire sample row sum. The chosen
probability has a smaller bound, because the comparison influences only
which of 0, 1 and δᵢ/s is selected. No operation-count claim for an LP
solver is used here. -/
open Finset
namespace Cube.Fit.OracleBits
open Coin

variable {V I : Type} [DecidableEq V] [Fintype I]
  {v t p q : I → ℚ} {k s : ℚ} {y : I → V → ℚ} {δ : ℚ → V → ℚ}
  {b : ℕ}

/-- Exponents in the numerator and denominator magnitude bounds. -/
def sumWidth (b m : ℕ) := m * (b + 1)
def coinWidth (b : ℕ) := b + b + 1
def leftWidth (b m : ℕ) := 2 + b + 1 + sumWidth b m + 1
def rightWidth (b m : ℕ) := sumWidth (coinWidth b) m
def scoreWidth (b m : ℕ) := sumWidth b m + sumWidth b m + 1

lemma four : Coin.Small 2 4 := by unfold Coin.Small; decide

lemma gate {x : ℚ} (h : Coin.Small b x) (P : Prop) [Decidable P] :
    Coin.Small b (if P then x else 0) := by
  split
  · exact h
  · exact small0

lemma small_below (A : I → Finset V) (v : I → ℚ) (hq : ∀ j, Coin.Small b (q j))
    (k s : ℚ) (i : V) :
    Coin.Small (sumWidth b (Fintype.card I)) (below A v q k s i) := by
  unfold below sumWidth
  rw [← card_univ]
  apply Coin.Small.sum
  exact fun j => gate (hq j) _

omit [DecidableEq V] in
lemma small_fromScale (hp : ∀ j, Coin.Small b (p j)) (t : I → ℚ)
    (hy : ∀ j i, Coin.Small b (y j i)) (s : ℚ) (i : V) :
    Coin.Small (rightWidth b (Fintype.card I)) (fromScale p t y s i) := by
  unfold fromScale rightWidth sumWidth
  rw [← card_univ]
  apply Coin.Small.sum
  exact fun j => (gate (hp j) _).mul (hy j i)

lemma small_hits (A : I → Finset V) (hp : ∀ j, Coin.Small b (p j)) (E : Finset V) :
    Coin.Small (sumWidth b (Fintype.card I))
      (∑ j, if (A j ∩ E).Nonempty then p j else 0) := by
  unfold sumWidth
  rw [← card_univ]
  apply Coin.Small.sum
  exact fun j => gate (hp j) _

lemma small_worth (A : I → Finset V) (hp : ∀ j, Coin.Small b (p j))
    (hq : ∀ j, Coin.Small b (q j)) (E : Finset V) :
    Coin.Small (scoreWidth b (Fintype.card I)) (worth A p q E) :=
  (small_hits A hp E).sub (small_hits A hq E)

lemma operands (A : I → Finset V) (v t : I → ℚ) (hp : ∀ j, Coin.Small b (p j))
    (hq : ∀ j, Coin.Small b (q j)) (k s : ℚ)
    (hδ : ∀ i, Coin.Small b (δ s i)) (hy : ∀ j i, Coin.Small b (y j i)) (i : V) :
    Coin.Small (leftWidth b (Fintype.card I)) (4 * δ s i * below A v q k s i) ∧
    Coin.Small (rightWidth b (Fintype.card I)) (fromScale p t y s i) :=
  ⟨(four.mul (hδ i)).mul (small_below A v hq k s i), small_fromScale hp t hy s i⟩

/-- Both signed cross-products used by the exact rational comparison. -/
lemma compare_cross {x z : ℚ} {d e : ℕ} (hx : Coin.Small d x) (hz : Coin.Small e z) :
    (x.num * (z.den : ℤ)).natAbs ≤ 2^(d+e) ∧
    (z.num * (x.den : ℤ)).natAbs ≤ 2^(d+e) :=
  ⟨cross hx hz, by rw [Nat.add_comm d e]; exact cross hz hx⟩

lemma small_coins (A : I → Finset V) (v t p q : I → ℚ) (k : ℚ)
    (hs : Coin.Small b s) (hδ : ∀ i, Coin.Small b (δ s i)) (y : I → V → ℚ) (i : V) :
    Coin.Small (coinWidth b) (coins A v t p q k s (δ s) y i) := by
  unfold coins
  split
  · rcases le_total 1 (δ s i / s) with h|h
    · rw [min_eq_left h]; exact small1
    · rw [min_eq_right h]; exact (hδ i).div hs
  · exact small0

/-- A simultaneous bound for all s in the list of computed scales.
The comparison of k vⱼ to s, the two large operands, and the selected
probability have different widths. The input bound includes the tables
actually returned by the fitting phase. -/
theorem oracle_widths (A : I → Finset V) (hv : ∀ j, Coin.Small b (v j))
    (ht : ∀ j, Coin.Small b (t j)) (hp : ∀ j, Coin.Small b (p j)) (hq : ∀ j, Coin.Small b (q j))
    (hk : Coin.Small b k) (hδ : ∀ j i, Coin.Small b (δ (t j) i))
    (hy : ∀ j i, Coin.Small b (y j i)) (j : I) (i : V) :
    (∀ l, Coin.Small (coinWidth b) (k * v l) ∧ Coin.Small b (t j)) ∧
    Coin.Small (leftWidth b (Fintype.card I)) (4 * δ (t j) i * below A v q k (t j) i) ∧
    Coin.Small (rightWidth b (Fintype.card I)) (fromScale p t y (t j) i) ∧
    Coin.Small (coinWidth b) (δ (t j) i / t j) ∧
    Coin.Small (coinWidth b) (coins A v t p q k (t j) (δ (t j)) y i) := by
  obtain ⟨hl,hr⟩ := operands A v t hp hq k (t j) (hδ j) hy i
  exact ⟨fun l => ⟨hk.mul (hv l), ht j⟩, hl, hr, (hδ j i).div (ht j),
    small_coins A v t p q k (ht j) (hδ j) y i⟩

/-- Specialize the checked conditional-expectation cost theorem directly
to the inclusion probabilities calculated by the separation algorithm. -/
theorem coin_round_cost [Fintype V] (A : I → Finset V) (v t : I → ℚ)
    (hp : ∀ j, Coin.Small b (p j)) (hq : ∀ j, Coin.Small b (q j)) (k : ℚ)
    (hs : Coin.Small b s) (hδ : ∀ i, Coin.Small b (δ s i)) (y : I → V → ℚ) (l : List V) :
    let u := coins A v t p q k s (δ s) y
    let out := measured (coinWidth b) A p q u l
    let n := Fintype.card V
    let m := Fintype.card I
    out.answer = Cube.Fit.round A p q u l ∧
    out.ops = l.length * (2*testOps A+4) + 3*n ∧
    out.ops ≤ arithmeticBound n m l.length ∧
    out.peak ≤ widthBound (coinWidth b) n m ∧
    out.ops * tariff out.peak ≤ bitBound (coinWidth b) n m l.length := by
  have hb : b ≤ coinWidth b := by unfold coinWidth; omega
  exact Coin.round_cost A (fun j => (hp j).mono hb) (fun j => (hq j).mono hb)
    (small_coins A v t p q k hs hδ y) l

end Cube.Fit.OracleBits

