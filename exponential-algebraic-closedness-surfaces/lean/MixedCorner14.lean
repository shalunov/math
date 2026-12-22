module
public import Slope9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14

/-- A full scalar tower on an extended interval; the zeroth bound can be real
    and comes from another (fixed) coordinate. Monotonicity is required for
    every positive derivative: it is not inferred from a bounded slope. -/
structure AxisTower (r : ℕ) (B : ℝ) (D : ℕ → ℝ → ℝ) : Prop where
  value : ∀ t ∈ Ioo (0:ℝ) 2, |D 0 t| ≤ B
  diff : ∀ j < r, ∀ t ∈ Ioo (0:ℝ) 2, HasDerivAt (D j) (D (j+1) t) t
  mono : ∀ j, 0 < j → j ≤ r →
    MonotoneOn (D j) (Ioo (0:ℝ) 2) ∨ AntitoneOn (D j) (Ioo (0:ℝ) 2)

variable {r : ℕ} {B : ℝ} {D : ℕ → ℝ → ℝ}

/-- Generalization of the Pass9 adjacent-secants estimate to arbitrary
    real zeroth-order bound and arbitrary shifted derivative towers. -/
private theorem interior (h : AxisTower r B D) (k : ℕ) (hk : k ≤ r)
    (δ : ℝ) (hd : 0 < δ) {x : ℝ} (hl : 2^k * δ < x) (hr : x + 2^k * δ < 2) :
    |D k x| * δ^k ≤ 2^k * B := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,mul_one,pow_zero,one_mul]
    simp only [pow_zero,one_mul] at hl hr
    exact h.value x ⟨by linarith,by linarith⟩
  | succ k ih =>
    rw [pow_succ] at hl hr
    have hδ : δ ≤ 2^k * δ := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
    have ha : 0 < x-δ := by linarith
    have hb : x+δ < 2 := by linarith
    have hf := h.diff k (by omega)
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
    let F := D (k+1)
    have hchoose : |F x| ≤ |F a| ∨ |F x| ≤ |F b| := by
      rcases h.mono (k+1) (by omega) hk with e|e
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

def growth (k : ℕ) : ℝ := (2:ℝ)^k * ((2:ℝ)^(k+1))^k

theorem axis_bound (h : AxisTower r B D) (k : ℕ) (hk : k ≤ r)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : |D k x| * x^k ≤ growth k * B := by
  let L := (2:ℝ)^(k+1)
  have hp : 0 < x := hx.1
  have hL : 0 < L := by unfold L; positivity
  have he : (2:ℝ)^k * (x/L) = x/2 := by unfold L; rw [pow_succ]; field_simp
  have H := interior h k hk (x/L) (by positivity) (x := x)
    (by rw [he];linarith) (by rw [he];linarith [hx.2])
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at H
  simpa only [L,growth,mul_right_comm _ B _] using H

/-- These hypotheses refer to the actual mixed partials on the doubled square.
    A chart constructor must supply them (including coordinatewise monotonicity);
    bounded first derivatives alone do not imply the conclusions. -/
structure MixedProfile (r : ℕ) (B : ℝ) (P : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop where
  sx : ∀ x ∈ Ioo (0:ℝ) 2, ∀ y ∈ Ioo (0:ℝ) 2, |P 1 0 x y| ≤ B
  sy : ∀ x ∈ Ioo (0:ℝ) 2, ∀ y ∈ Ioo (0:ℝ) 2, |P 0 1 x y| ≤ B
  dx : ∀ i < r, ∀ j ≤ r, ∀ x ∈ Ioo (0:ℝ) 2, ∀ y ∈ Ioo (0:ℝ) 2,
    HasDerivAt (fun v => P i j v y) (P (i+1) j x y) x
  dy : ∀ j < r, ∀ i ≤ r, ∀ x ∈ Ioo (0:ℝ) 2, ∀ y ∈ Ioo (0:ℝ) 2,
    HasDerivAt (P i j x) (P i (j+1) x y) y
  mx : ∀ i, 0 < i → i ≤ r → ∀ j ≤ r, ∀ y ∈ Ioo (0:ℝ) 2,
    MonotoneOn (fun x => P i j x y) (Ioo (0:ℝ) 2) ∨ AntitoneOn (fun x => P i j x y) (Ioo (0:ℝ) 2)
  my : ∀ j, 0 < j → j ≤ r → ∀ i ≤ r, ∀ x ∈ Ioo (0:ℝ) 2,
    MonotoneOn (P i j x) (Ioo (0:ℝ) 2) ∨ AntitoneOn (P i j x) (Ioo (0:ℝ) 2)

variable {P : ℕ → ℕ → ℝ → ℝ → ℝ}

theorem transpose (h : MixedProfile r B P) :
    MixedProfile r B (fun i j x y => P j i y x) where
  sx x hx y hy := h.sy y hy x hx
  sy x hx y hy := h.sx y hy x hx
  dx i hi j hj x hx y hy := h.dy i hi j hj y hy x hx
  dy j hj i hi x hx y hy := h.dx j hj i hi y hy x hx
  mx i hp hi j hj y hy := h.my i hp hi j hj y hy
  my j hp hj i hi x hx := h.mx j hp hj i hi x hx

/-- A mixed derivative saves a power of the first coordinate: estimate its
    horizontal derivatives from the bounded gradient, then its vertical ones. -/
theorem from_x (h : MixedProfile r B P) (i j : ℕ) (hi : i+1 ≤ r) (hj : j ≤ r)
    {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    |P (i+1) j x y| * x^i * y^j ≤ growth i * growth j * B := by
  have hx' : x ∈ Ioo (0:ℝ) 2 := ⟨hx.1,hx.2.trans (by norm_num)⟩
  have xp : 0 < x^i := pow_pos hx.1 _
  have first (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 2) :
      |P (i+1) 0 x t| ≤ (growth i * B) / x^i := by
    apply (le_div_iff₀ xp).mpr
    let D := fun (k : ℕ) u => P (k+1) 0 u t
    have H : AxisTower i B D := ⟨fun u hu => h.sx u hu t ht,
      fun k hk u hu => h.dx (k+1) (by omega) 0 (by omega) u hu t ht,
      fun k hk hk' => h.mx (k+1) (by omega) (by omega) 0 (by omega) t ht⟩
    exact axis_bound H i le_rfl hx
  have H : AxisTower j ((growth i * B) / x^i) (fun k => P (i+1) k x) := ⟨first,
    fun k hk t ht => h.dy k (by omega) (i+1) hi x hx' t ht,
    fun k hk hk' => h.my k hk (by omega) (i+1) hi x hx'⟩
  have G := axis_bound H j le_rfl hy
  have M := mul_le_mul_of_nonneg_right G xp.le
  calc
    _ = (|P (i+1) j x y| * y^j) * x^i := by ring
    _ ≤ _ := M
    _ = _ := by field_simp

theorem from_y (h : MixedProfile r B P) (i j : ℕ) (hi : i ≤ r) (hj : j+1 ≤ r)
    {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    |P i (j+1) x y| * x^i * y^j ≤ growth i * growth j * B := by
  simpa only [mul_right_comm _ (y^j) (x^i),mul_comm (growth j) (growth i)]
    using from_x (transpose h) j i hj hi hy hx

end EAC.ResultI.Count.HP.Geo.Corner14
end
