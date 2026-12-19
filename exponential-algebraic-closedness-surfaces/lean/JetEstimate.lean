module
public import Frontier6
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count
namespace HP

abbrev Space (p : ℕ) := Fin p → ℝ
abbrev Index (p : ℕ) := Fin p → ℕ

variable {p r : ℕ}

def cube (x : Space p) := ∀ i, 0 < x i ∧ x i < 1
def mix (x y : Space p) (t : ℝ) : Space p := fun i => x i + t * (y i - x i)
def bump (a : Index p) (i : Fin p) : Index p := fun j => a j + if j = i then 1 else 0

def near (δ : ℝ) (x y : Space p) := ∀ i, |y i - x i| ≤ δ

theorem segment {x y : Space p} (hx : cube x) (hy : cube y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    cube (mix x y t) := by
  intro i
  unfold mix
  rcases le_total (x i) (y i) with h|h
  · constructor
    · exact add_pos_of_pos_of_nonneg (hx i).1 (mul_nonneg ht.1 (sub_nonneg.mpr h))
    · nlinarith [(hy i).2, ht.2]
  · constructor
    · nlinarith [(hy i).1, ht.2]
    · nlinarith [(hx i).2, ht.1]

theorem segment_near {δ : ℝ} {x y : Space p} (h : near δ x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    near δ x (mix x y t) := by
  intro i
  rw [mix,add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (h i)

theorem sum_abs {ι : Type} [Fintype ι] (f : ι → ℝ) {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ (Fintype.card ι : ℝ)*B := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => |f i|) B (fun i _ => h i)

/-- A rectangular array of derivatives. Only differentiation on straight segments
inside the open parameter cube is required. -/
def Coherent (r : ℕ) (D : Index p → Space p → ℝ) :=
  ∀ a, (∀ i, a i < r) → ∀ x y, cube x → cube y → ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => D a (mix x y s))
      (∑ i, (y i - x i) * D (bump a i) (mix x y t)) t

def loss (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + p * loss p k

theorem one_step {D : Index p → Space p → ℝ} (hd : Coherent r D) (a : Index p)
    (ha : ∀ i, a i < r) {x y : Space p} (hx : cube x) (hy : cube y)
    {δ B : ℝ} (hn : near δ x y) (hδ : 0 ≤ δ)
    (h : ∀ i z, cube z → near δ x z → |D (bump a i) z| ≤ B) :
    |D a y - D a x| ≤ p * (δ*B) := by
  let f := fun t => D a (mix x y t)
  let g := fun t => ∑ i, (y i - x i) * D (bump a i) (mix x y t)
  have hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t := hd a ha x y hx hy
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  have h₀ : mix x y 0 = x := by funext i; simp [mix]
  have h₁ : mix x y 1 = y := by funext i; simp [mix]
  simp only [f,h₁,h₀,sub_zero,div_one] at e
  rw [← e,← Fintype.card_fin p]
  have ht' := Ioo_subset_Icc_self ht
  apply sum_abs
  intro i
  rw [abs_mul]
  exact mul_le_mul (hn i) (h i _ (segment hx hy ht') (segment_near hn ht')) (abs_nonneg _) hδ

theorem estimate {D : Index p → Space p → ℝ} (hd : Coherent r D)
    {x : Space p} (hx : cube x) (hs : ∀ a, (∀ i, a i < r) → |D a x| ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ a, (∀ i, a i ≤ r) → ∀ y, cube y → |D a y| ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) (hle : δ ≤ 1) (k : ℕ) (a : Index p) (ha : ∀ i, a i + k ≤ r)
    (y : Space p) (hy : cube y) (hn : near δ x y) :
    |D a y| ≤ (loss p k : ℝ)*(1 + M * δ^k) := by
  induction k generalizing a y with
  | zero =>
    simp only [loss,Nat.cast_one,one_mul,pow_zero,mul_one]
    exact (hb a ha y hy).trans (le_add_of_nonneg_left zero_le_one)
  | succ k ih =>
    have hl : ∀ i, a i < r := fun i => by have := ha i; omega
    have h := one_step (B := (loss p k:ℝ)*(1+M*δ^k)) hd a hl hx hy hn hδ
      (fun i => ih (bump a i) (fun j => by have := ha j; unfold bump; split <;> omega))
    have ho : |D a y| ≤ |D a y - D a x| + |D a x| := by
      simpa only [sub_add_cancel] using abs_add_le (D a y - D a x) (D a x)
    refine (ho.trans (add_le_add h (hs _ hl))).trans ?_
    rw [loss,Nat.cast_add,Nat.cast_one,Nat.cast_mul,pow_succ]
    linarith [mul_nonneg (show 0 ≤ (p:ℝ) * loss p k by positivity) (sub_nonneg.mpr hle),
      show 0 ≤ M * δ^k * δ by positivity]

end HP
end EAC.ResultI.Count
end
