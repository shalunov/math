module
public import Extract9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo

/-- A scalar coordinate on an interval. Only the first derivative needs
a uniform size bound. Higher derivatives may diverge at the endpoints. -/
structure Profile (r B : ℕ) (D : ℕ → ℝ → ℝ) : Prop where
  value : ∀ t ∈ Ioo (0:ℝ) 1, |D 0 t| ≤ 1
  slope : ∀ t ∈ Ioo (0:ℝ) 2, |D 1 t| ≤ B
  diff : ∀ j < r, ∀ t ∈ Ioo (0:ℝ) 2, HasDerivAt (D j) (D (j+1) t) t
  mono : ∀ j, 2 ≤ j → j ≤ r →
    MonotoneOn (D j) (Ioo (0:ℝ) 2) ∨ AntitoneOn (D j) (Ioo (0:ℝ) 2)

variable {r B k : ℕ} {D : ℕ → ℝ → ℝ}

theorem diff_witness {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo (0:ℝ) 2, HasDerivAt f (g t) t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 2) :
    ∃ c ∈ Ioo a b, g c * (b-a) = f b - f a := by
  have sub : Icc a b ⊆ Ioo (0:ℝ) 2 := fun t ht =>
    ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun t ht => (h t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => h t (sub (Ioo_subset_Icc_self ht)))
  exact ⟨c,hc,(eq_div_iff (sub_pos.mpr hab).ne').mp he⟩

/-- Test a monotone derivative against adjacent difference quotients.
The distance to either endpoint is budgeted for every induction step. -/
theorem interior_bound (h : Profile r B D) (k : ℕ) (hk : k+1 ≤ r)
    (δ : ℝ) (hd : 0 < δ) {x : ℝ} (hl : 2^k * δ < x) (hr : x + 2^k * δ < 2) :
    |D (k+1) x| * δ^k ≤ 2^k * B := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,mul_one,pow_zero,one_mul]
    simp only [pow_zero,one_mul] at hl hr
    exact h.slope x ⟨by linarith,by linarith⟩
  | succ k ih =>
    rw [pow_succ] at hl hr
    have hδ : δ ≤ 2^k * δ := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
    have ha : 0 < x-δ := by linarith
    have hb : x+δ < 2 := by linarith
    have hf := h.diff (k+1) hk
    obtain ⟨a,ha',ea⟩ := diff_witness hf ha (show x-δ < x by linarith) (by linarith)
    obtain ⟨b,hb',eb⟩ := diff_witness hf (show 0 < x by linarith)
      (show x < x+δ by linarith) hb
    rw [show x-(x-δ) = δ by ring] at ea
    rw [show x+δ-x = δ by ring] at eb
    have hx := ih (by omega) (x := x) (by linarith) (by linarith)
    have hm := ih (by omega) (x := x-δ) (by linarith) (by linarith)
    have hp := ih (by omega) (x := x+δ) (by linarith) (by linarith)
    have diff (z u v : ℝ) (e : z * δ = u - v)
        (hu : |u| * δ^k ≤ 2^k * B) (hv : |v| * δ^k ≤ 2^k * B) :
        |z| * δ^(k+1) ≤ 2^(k+1) * B := by
      rw [pow_succ',← mul_assoc,← abs_of_pos hd,← abs_mul,e,abs_of_pos hd]
      apply (mul_le_mul_of_nonneg_right (abs_sub ..) (by positivity : 0 ≤ δ^k)).trans
      rw [add_mul,pow_succ]
      linarith
    have ba := diff _ _ _ ea hx hm
    have bb := diff _ _ _ eb hp hx
    have hu : x ∈ Ioo (0:ℝ) 2 := ⟨by linarith,by linarith⟩
    have hua : a ∈ Ioo (0:ℝ) 2 := ⟨ha.trans ha'.1,ha'.2.trans hu.2⟩
    have hub : b ∈ Ioo (0:ℝ) 2 := ⟨hu.1.trans hb'.1,hb'.2.trans hb⟩
    let F := D (k+1+1)
    have hchoose : |F x| ≤ |F a| ∨ |F x| ≤ |F b| := by
      rcases h.mono (k+1+1) (by omega) hk with e|e
      · have h1 : F a ≤ F x := e hua hu ha'.2.le
        have h2 : F x ≤ F b := e hu hub hb'.1.le
        rcases le_total (F x) 0 with h|h
        · exact .inl (by rw [abs_of_nonpos h]; linarith [neg_le_abs (F a)])
        exact .inr (by rw [abs_of_nonneg h]; linarith [le_abs_self (F b)])
      have h1 : F x ≤ F a := e hua hu ha'.2.le
      have h2 : F b ≤ F x := e hu hub hb'.1.le
      rcases le_total (F x) 0 with h|h
      · exact .inr (by rw [abs_of_nonpos h]; linarith [neg_le_abs (F b)])
      exact .inl (by rw [abs_of_nonneg h]; linarith [le_abs_self (F a)])
    rcases hchoose with e|e
    · exact (mul_le_mul_of_nonneg_right e (by positivity)).trans ba
    exact (mul_le_mul_of_nonneg_right e (by positivity)).trans bb

theorem endpoint_bound (h : Profile r B D) (k : ℕ) (hk : k+1 ≤ r)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    |D (k+1) x| * x^k ≤ ↑(2^k * B * (2^(k+1))^k : ℕ) := by
  let L := (2:ℝ)^(k+1)
  have hp : 0 < x := hx.1
  have hL : 0 < L := by unfold L; positivity
  have he : (2:ℝ)^k * (x/L) = x/2 := by unfold L; rw [pow_succ]; field_simp
  have hd := interior_bound h k hk (x/L) (by positivity) (x := x)
    (by rw [he];linarith) (by rw [he];linarith [hx.2])
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at hd
  push_cast
  exact hd
end EAC.ResultI.Count.HP.Geo
end
