import RR.Subdivide
open scoped Classical
namespace RR.Separation.Mesh
noncomputable section
variable {P N : Prop} {D : ℕ → ℕ → ℕ → Prop}

theorem parity (k : ℕ) : ∃ j, k = j+j ∨ k = j+j+1 := ⟨k/2,by omega⟩
theorem arranged (g : Mesh P N D) (b : P ∨ N) (n : ℕ) :
    (∀ k ≤ 2^n, D 0 n k → ¬ D 1 n k) ∧
    (∀ k < 2^n, D 0 n (k+1) ∨ D 1 n k) := by
  induction n with
  | zero =>
    constructor
    · intro k _ u v
      simp [g.1] at u v
      omega
    intro k t
    have a : k = 0 := by simpa using t
    simpa [a,g.1] using b
  | succ n ih =>
    rw [pow_succ]
    constructor
    · intro k t
      obtain ⟨j,rfl|rfl⟩ := parity k
      · rw [g.2.1,g.2.1]; exact ih.1 j (by omega)
      exact (g.2.2 n j (ih.2 j (by omega))).2.1
    intro k t
    obtain ⟨j,rfl|rfl⟩ := parity k
    · rw [g.2.1]
      exact or_iff_not_imp_right.mpr (g.2.2 n j (ih.2 j (by omega))).1
    rw [show j+j+1+1 = j+1+(j+1) by omega,g.2.1]
    exact or_iff_not_imp_right.mpr (g.2.2 n j (ih.2 j (by omega))).2.2

theorem persistent (g : Mesh P N D) (s n k m : ℕ) :
    D s (n+m) (k*2^m) ↔ D s n k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,pow_succ,← mul_assoc,mul_two,g.2.1,ih]

theorem ordered (g : Mesh P N D) (b : P ∨ N) {n i j : ℕ}
    (l : i ≤ j) (t : j ≤ 2^n) (u : D 0 n i) : ¬ D 1 n j := by
  induction j,l using Nat.le_induction with
  | base => exact (arranged g b n).1 i t u
  | succ j _ ih =>
    have a := (arranged g b n).2 j (by omega)
    exact (arranged g b n).1 _ t (a.resolve_right (ih (by omega)))

def ratio (n i : ℕ) := (i:ℝ)/2^n
def low (D : ℕ → ℕ → ℕ → Prop) (n i : ℕ) := i ≤ 2^n ∧ (i=0 ∨ D 1 n i)
def high (D : ℕ → ℕ → ℕ → Prop) (n i : ℕ) := i ≤ 2^n ∧ (i=2^n ∨ D 0 n i)

theorem ratio_le {n i : ℕ} (a : i ≤ 2^n) : ratio n i ≤ 1 := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
  rw [one_mul]
  exact_mod_cast a

theorem sandwich (g : Mesh P N D) (b : P ∨ N) {n i m j : ℕ}
    (l : low D n i) (h : high D m j) : ratio n i ≤ ratio m j := by
  rcases l with ⟨t,rfl|a⟩
  · unfold ratio; simp only [Nat.cast_zero,zero_div]; positivity
  rcases h with ⟨_,rfl|c⟩
  · have e : ratio m (2^m) = 1 := by simp [ratio]
    rw [e]; exact ratio_le t
  unfold ratio
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have e : i*2^m ≤ j*2^n := by
    by_contra! z
    have v := (persistent g 0 m j n).mpr c
    rw [add_comm m n] at v
    exact ordered g b z.le (by rw [pow_add]; exact Nat.mul_le_mul_right _ t) v
      ((persistent g 1 n i m).mpr a)
  exact_mod_cast e

def below (D : ℕ → ℕ → ℕ → Prop) : Set ℝ := {x | ∃ n i, low D n i ∧ x = ratio n i}
theorem zero_below : (0:ℝ) ∈ below D :=
  ⟨0,0,⟨Nat.zero_le _,Or.inl rfl⟩,by simp [ratio]⟩
theorem one_above (x : ℝ) (u : x ∈ below D) : x ≤ 1 := by
  obtain ⟨_,_,a,rfl⟩ := u
  exact ratio_le a.1

def value (D : ℕ → ℕ → ℕ → Prop) : Set.Icc (0:ℝ) 1 :=
  ⟨sSup (below D),le_csSup ⟨1,fun _ => one_above _⟩ zero_below,csSup_le ⟨_,zero_below⟩ one_above⟩

theorem from_low {n i : ℕ} (u : low D n i) : ratio n i ≤ (value D).val :=
  le_csSup ⟨1,fun _ => one_above _⟩ (show ratio n i ∈ below D from ⟨n,i,u,rfl⟩)

theorem from_high (g : Mesh P N D) (b : P ∨ N) {n i : ℕ} (u : high D n i) :
    (value D).val ≤ ratio n i := by
  apply csSup_le (show (below D).Nonempty from ⟨0,zero_below⟩)
  rintro x ⟨k,j,l,rfl⟩
  exact sandwich g b l u

theorem narrow (g : Mesh P N D) (b : P ∨ N) (n : ℕ) :
    ∃ i j, low D n i ∧ high D n j ∧ j ≤ i+2 := by
  let s := (Finset.range (2^n+1)).filter (low D n)
  have a : s.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
    Nat.zero_le _,Or.inl rfl⟩⟩
  let i := s.max' a
  have l : low D n i := (Finset.mem_filter.mp (s.max'_mem a)).2
  by_cases t : i+1 < 2^n
  · have e : ¬D 1 n (i+1) := by
      intro h
      have u : i+1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),t.le,Or.inr h⟩
      exact (Nat.not_succ_le_self i) (s.le_max' _ u)
    exact ⟨i,i+2,l,⟨t,Or.inr (((arranged g b n).2 (i+1) t).resolve_right e)⟩,le_rfl⟩
  exact ⟨i,2^n,l,⟨le_rfl,Or.inl rfl⟩,by omega⟩

theorem outside (g : Mesh P N D) (b : P ∨ N) (a : ¬P) : 1/2 ≤ (value D).val := by
  have u := (g.2.2 0 0 ((arranged g b 0).2 0 (by norm_num))).2.2
  have l : low D 1 1 := ⟨by decide,Or.inr (by_contra fun h => a (by simpa [g.1] using u h))⟩
  simpa [ratio] using from_low l

theorem inside (g : Mesh P N D) (b : P ∨ N) (a : ¬N) : (value D).val < 1/2 := by
  have t : ¬ D 1 1 0 := by rw [show (0:ℕ)=0+0 by rfl,g.2.1]; simpa [g.1]
  have l : high D 2 1 := ⟨by decide,Or.inr ((g.2.2 1 0
    ((arranged g b 1).2 0 (by norm_num))).1 t)⟩
  exact (from_high g b l).trans_lt (by norm_num [ratio])
end
end RR.Separation.Mesh
