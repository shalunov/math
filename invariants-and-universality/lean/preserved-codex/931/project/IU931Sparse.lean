import IU931Thin
import IU931Prefix

/-! A sparse continuous cube in the common Gδ set of the thinning. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set
open JPCube (Cantor)

/-- A single finite stretch of the fixed tail forces membership in V,
uniformly over the finitely many choices of the preceding bits. -/
private theorem sparse_cutoff (α : Cantor) {V : Set Cantor} (op : IsOpen V) (a : ℕ)
    (hit : ∀ b : Cantor, (fun j => if j < a then b j else α j) ∈ V) :
    ∃ M : ℕ, ∀ x : Cantor, (∀ j, a ≤ j → j < M → x j = α j) → x ∈ V := by
  have starts (b : Fin a → Bool) : overwrite a b α ∈ V := by
    have eq : (fun j => if j < a then overwrite a b α j else α j) = overwrite a b α := by
      funext j
      by_cases h : j < a <;> simp [overwrite, h]
    exact eq ▸ hit (overwrite a b α)
  choose N _ sub using fun b => JPCube.exists_prefix op (starts b) a
  obtain ⟨M, hM⟩ := (finite_range N).bddAbove
  refine ⟨M, fun x hx => ?_⟩
  let b : Fin a → Bool := fun j => x j.val
  apply sub b
  refine PiNat.mem_cylinder_iff.mpr fun j hj => ?_
  by_cases h : j < a
  · simp only [overwrite, dite_eq_left h, b]
  · rw [overwrite, dite_eq_right h]
    exact hx j (le_of_not_gt h) (hj.trans_le (hM (mem_range_self b)))

/-- Read the nth input bit at the last site before a(n+1). Resetting
an initial segment to α preserves every stretch forced by the cutoffs. -/
theorem sparse_cube (α : Cantor) (U : ℕ → Set Cantor) (op : ∀ n, IsOpen (U n))
    (hit : ∀ a (b : Cantor) n, (fun j => if j < a then b j else α j) ∈ U n) :
    ∃ B : ℕ → ℕ → ℕ, ∀ a : ℕ → ℕ, StrictMono a → (∀ n, B (a n) n < a (n+1)) →
      ∃ P : Cantor → Cantor, Continuous P ∧
        (∀ (n : ℕ) (c : Cantor), ∃ b : Fin (a n) → Bool, ∀ d : Cantor,
          (∀ j < n, d j = c j) → ∃ x ∈ ⋂ n, U n,
            (∀ j < a (n+1)-1, x j = α j) ∧ P d = overwrite (a n) b x) ∧
        (∀ (n : ℕ) (c d : Cantor), c n = false → d n = true →
          (∀ j, j ≠ n → c j = d j) → ∃ (b : Fin (a n) → Bool) (x y : Cantor),
            x ∈ ⋂ n, U n ∧ y ∈ ⋂ n, U n ∧ (∀ j < a (n+1)-1, x j = α j) ∧
            (∀ j < a (n+1)-1, y j = α j) ∧ P c = overwrite (a n) b x ∧
            P d = overwrite (a n) b y ∧ x (a (n+1)-1) = false ∧ y (a (n+1)-1) = true ∧
            ∀ j, j ≠ a (n+1)-1 → x j = y j) := by
  classical
  choose B bound using fun r n => sparse_cutoff α (op n) r (fun b => hit r b n)
  refine ⟨B, fun a ha far => ?_⟩
  let t (n : ℕ) := a (n+1)-1
  have lo (n : ℕ) : a n ≤ t n := Nat.le_pred_of_lt (ha (Nat.lt_succ_self n))
  have earlier {m n : ℕ} (h : m < n) : t m < a n := by
    have pos : 0 < a (m+1) := (Nat.zero_le _).trans_lt (ha (Nat.lt_succ_self m))
    exact (Nat.sub_lt pos Nat.one_pos).trans_le (ha.monotone (Nat.succ_le_of_lt h))
  have ht : StrictMono t := fun _ n h => (earlier h).trans_le (lo n)
  let P (c : Cantor) (j : ℕ) := if h : j ∈ range t then c h.choose else α j
  have cont : Continuous P := by
    apply continuous_pi
    intro j
    by_cases h : j ∈ range t
    · simp only [P, dite_eq_left h]
      exact continuous_apply _
    · simp only [P, dite_eq_right h]
      exact continuous_const
  have bit (c : Cantor) (n : ℕ) : P c (t n) = c n := by
    have h : t n ∈ range t := mem_range_self n
    simp only [P, dite_eq_left h, ht.injective h.choose_spec]
  have gap (c : Cantor) (n j : ℕ) (h : a n ≤ j) (hj : j < t n) : P c j = α j := by
    have out : j ∉ range t := by
      rintro ⟨m, rfl⟩
      exact (earlier (ht.lt_iff_lt.mp hj)).not_ge h
    exact dite_eq_right out
  let tail (n : ℕ) (c : Cantor) (j : ℕ) := if j < t n then α j else P c j
  have good (n : ℕ) (c : Cantor) : tail n c ∈ ⋂ i, U i := by
    refine mem_iInter.mpr fun i => bound (a i) i _ ?_
    intro j lo' hi
    by_cases h : j < t n
    · exact ite_eq_left h
    · simp only [tail, ite_eq_right h]
      exact gap c i j lo' (hi.trans_le (Nat.le_pred_of_lt (far i)))
  have left (n : ℕ) (c : Cantor) : ∀ j < t n, tail n c j = α j :=
    fun _ h => ite_eq_left h
  have mid (n : ℕ) (c : Cantor) : tail n c (t n) = c n := by
    simp only [tail, ite_eq_right (lt_irrefl _), bit]
  let front (n : ℕ) (c : Cantor) : Fin (a n) → Bool := fun j => P c j.val
  have join (n : ℕ) (c d : Cantor) (he : ∀ j < n, d j = c j) :
      P d = overwrite (a n) (front n c) (tail n d) := by
    funext j
    by_cases h : j < a n
    · rw [overwrite, dite_eq_left h]
      change P d j = P c j
      by_cases hu : j ∈ range t
      · obtain ⟨m, rfl⟩ := hu
        rw [bit, bit]
        exact he m (ha.lt_iff_lt.mp ((lo m).trans_lt h))
      · simp only [P, dite_eq_right hu]
    · rw [overwrite, dite_eq_right h]
      unfold tail
      by_cases hj : j < t n
      · rw [ite_eq_left hj, gap d n j (le_of_not_gt h) hj]
      · rw [ite_eq_right hj]
  refine ⟨P, cont, fun n c => ⟨front n c, fun d h =>
    ⟨tail n d, good n d, left n d, join n c d h⟩⟩, ?_⟩
  intro n c d hc hd he
  refine ⟨front n c, tail n c, tail n d, good n c, good n d, left n c, left n d,
    join n c c (fun _ _ => rfl), join n c d (fun j h => (he j h.ne).symm),
    (mid n c).trans hc, (mid n d).trans hd, ?_⟩
  intro j hj
  by_cases h : j < t n
  · exact (left n c j h).trans (left n d j h).symm
  simp only [tail, ite_eq_right h]
  by_cases hu : j ∈ range t
  · obtain ⟨m, rfl⟩ := hu
    rw [bit, bit]
    exact he m (fun e => hj (congrArg t e))
  · simp only [P, dite_eq_right hu]

end InvariantsUniversality.ProductsAndOrbit931
