module
public import Steiner.Family
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Steiner.Density
open Filter Topology

noncomputable section

abbrev R := ZMod 209

/-- A real represented by a rational with prescribed residue at 11 and 19.
The denominator is chosen congruent to one. -/
def Rep (x : ℝ) (r : R) := ∃ a d : ℤ, (a:R) = r ∧ (d:R) = 1 ∧ x*d = a

namespace Rep
variable {x y : ℝ} {r s t : R}

lemma denom {d : ℤ} (hd : (d:R) = 1) : (d:ℝ) ≠ 0 := by
  intro h
  have he : d = 0 := by exact_mod_cast h
  rw [he,Int.cast_zero] at hd
  exact (by decide : (0:R) ≠ 1) hd

lemma rational (h : Rep x r) : ∃ a : ℚ, (a:ℝ) = x := by
  obtain ⟨a,d,_,hd,he⟩ := h
  exact ⟨a/d,by push_cast; exact (div_eq_iff (denom hd)).mpr he.symm⟩

lemma integer (a : ℤ) : Rep a a := ⟨a,1,rfl,by simp,by simp⟩
lemma zero : Rep 0 0 := by simpa using integer 0
lemma one : Rep 1 1 := by simpa using integer 1
lemma two : Rep 2 2 := by simpa using integer 2

lemma add (h : Rep x r) (k : Rep y s) : Rep (x+y) (r+s) := by
  obtain ⟨a,d,rfl,hd,he⟩ := h
  obtain ⟨b,g,rfl,hg,hf⟩ := k
  refine ⟨a*g+b*d,d*g,by simp [hd,hg],by simp [hd,hg],?_⟩
  push_cast
  rw [← he,← hf]
  ring

lemma neg (h : Rep x r) : Rep (-x) (-r) := by
  obtain ⟨a,d,rfl,hd,he⟩ := h
  exact ⟨-a,d,by simp,hd,by push_cast; rw [neg_mul,he]⟩

lemma sub (h : Rep x r) (k : Rep y s) : Rep (x-y) (r-s) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma mul (h : Rep x r) (k : Rep y s) : Rep (x*y) (r*s) := by
  obtain ⟨a,d,rfl,hd,he⟩ := h
  obtain ⟨b,g,rfl,hg,hf⟩ := k
  refine ⟨a*b,d*g,by simp,by simp [hd,hg],?_⟩
  push_cast
  rw [← he,← hf]
  ring

lemma sq (h : Rep x r) : Rep (x^2) (r^2) := by simpa only [pow_two] using h.mul h

lemma inv (h : Rep x r) (hs : r*s = 1) : Rep x⁻¹ s := by
  obtain ⟨a,d,rfl,hd,he⟩ := h
  have ha : ((a*(s.val:ℤ):ℤ):R) = 1 := by simpa using hs
  refine ⟨d*(s.val:ℤ),a*(s.val:ℤ),by simp [hd],ha,?_⟩
  have ne := denom ha
  push_cast at ne ⊢
  rw [← he] at ne ⊢
  have hx : x ≠ 0 := by intro eq; simp [eq] at ne
  rw [mul_assoc,inv_mul_cancel_left₀ hx]

lemma div (h : Rep x r) (k : Rep y s) (ht : s*t = 1) : Rep (x/y) (r*t) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv ht)

end Rep

def den (n : ℕ) := (209:ℤ) * n + 1
def num (x : ℝ) (r : R) (n : ℕ) := (r.val:ℤ) + 209 * ⌊(x * den n - r.val) / 209⌋
def approx (x : ℝ) (r : R) (n : ℕ) := (num x r n:ℝ) / den n

lemma den_pos (n : ℕ) : 0 < (den n:ℝ) := by unfold den; push_cast; positivity

theorem approx_rep (x : ℝ) (r : R) (n : ℕ) : Rep (approx x r n) r := by
  have hz : (209:R) = 0 := by decide
  exact ⟨num x r n,den n,by simp [num,hz],by simp [den,hz],
    div_mul_cancel₀ _ (den_pos n).ne'⟩

theorem approx_lim (x : ℝ) (r : R) : Tendsto (approx x r) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (209/ε)
  filter_upwards [eventually_ge_atTop k] with n hn
  have h1 : 209 < ε * (den n : ℝ) := by
    rw [div_lt_iff₀ hε] at hk
    have hl : (k:ℝ) ≤ den n := by
      have : (k:ℝ) ≤ n := by exact_mod_cast hn
      unfold den; push_cast; linarith
    linarith [mul_le_mul_of_nonneg_left hl hε.le]
  let y := (x * den n - r.val) / 209
  have ha := Int.floor_le y
  have hb := Int.lt_floor_add_one y
  have nc : (num x r n:ℝ) = (r.val:ℝ)+209*(⌊y⌋:ℝ) := by unfold num y; push_cast; rfl
  have gl : x*(den n:ℝ) - 209 < num x r n := by
    rw [nc]; unfold y at hb; unfold y; linarith
  have gr : (num x r n:ℝ) ≤ x*(den n:ℝ) := by
    rw [nc]; unfold y at ha; unfold y; linarith
  rw [Real.dist_eq,abs_lt]
  unfold approx
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ (den_pos n)]
    linarith
  have hu := (div_le_iff₀ (den_pos n)).mpr gr
  linarith

end
end Steiner.Density
