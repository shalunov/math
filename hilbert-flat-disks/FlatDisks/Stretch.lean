module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# Colored crossings force stretch

For each proper real inner product target, fix more colors than can be
packed into a bounded target ball. If the squared slopes of neither family
of grid lines increase appreciably on refinement, a finite averaging
argument finds a block on which the row and column displacements are
nearly constant. Their diagonal agreements and off-diagonal separation
then violate the packing bound. The idea of colored crossings comes from
OpenAI, *A doubling Hilbert subset with no finite-dimensional bi-Lipschitz
embedding* (2026). No proof code is imported from that work.
-/

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace lp ENNReal BigOperators
open MeasureTheory Set Finset
namespace FlatDisks

set_option maxHeartbeats 800000

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A finite packing obstruction, using the target's compact closed balls. -/
def NoPack (Y : Type) [NormedAddCommGroup Y] (D : ℝ) (n : ℕ) : Prop :=
  ∀ v : Fin n → Y, (∀ i, ‖v i‖ ≤ 2 * D) →
    (∀ i j, i ≠ j → 1 / 2 ≤ ‖v i - v j‖) → False

theorem exists_noPack (Y : Type) [NormedAddCommGroup Y] [ProperSpace Y] (D : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ NoPack Y D n := by
  classical
  obtain ⟨t, _, ht, hc⟩ := (isCompact_closedBall (0 : Y) (2 * D)).finite_cover_balls
      (show (0 : ℝ) < 1 / 4 by norm_num)
  let := ht.fintype
  refine ⟨Fintype.card t + 1, Nat.succ_pos _, ?_⟩
  intro v hv hsep
  have hx : ∀ i, ∃ y : t, dist (v i) y < 1 / 4 := by
    intro i
    obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.mp (hc (show v i ∈ Metric.closedBall (0 : Y) (2 * D)
      by simpa [Metric.mem_closedBall] using hv i))
    exact ⟨⟨y, hy⟩, Metric.mem_ball.mp hy'⟩
  choose p hp using hx
  have hinj : Function.Injective p := by
    intro i j eq
    by_contra ne
    have h := hp i
    rw [eq] at h
    have H := hsep i j ne
    rw [← dist_eq_norm] at H
    linarith [dist_triangle_right (v i) (v j) (p j : Y), hp j]
  have hc' := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hc'
  omega

omit [InnerProductSpace ℝ Y] in
/-- Displacement vectors at the horizontal and vertical colored sheets
are inconsistent with nearly constant displacement on each line. -/
theorem crossing {D : ℝ} {n : ℕ} (np : NoPack Y D n)
    (R S : Fin n → Fin n → Y)
    (diag : ∀ i, R i i = S i i)
    (bounded : ∀ i, ‖R i i‖ ≤ 2 * D)
    (gap : ∀ i j, i ≠ j → 1 ≤ ‖R i j - S j i‖)
    (rows : ∀ i j, ‖R i j - R i i‖ ≤ 1 / 4)
    (cols : ∀ i j, ‖S i j - S i i‖ ≤ 1 / 4) : False := by
  refine np (fun i => R i i) bounded fun i j hij => ?_
  have h1 := norm_sub_le_norm_sub_add_norm_sub (R i j) (R i i) (S j i)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (R i i) (R j j) (S j i)
  have h3 := cols j i
  rw [← diag, norm_sub_rev] at h3
  linarith [rows i j, gap i j hij]

section Line
variable {n m : ℕ} {h W D : ℝ}
def slope (F : ℝ → Y) (x s : ℝ) : Y := s⁻¹ • (F (x+s) - F x)

theorem slope_le {F : ℝ → Y} {x s : ℝ} (hs : 0 < s)
    (hb : ‖F (x+s) - F x‖ ≤ D * s) : ‖slope F x s‖ ≤ D := by
  rw [slope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs]
  rwa [mul_comm]

theorem slope_sub {F G : ℝ → Y} {x y s a : ℝ} (hs : 0 < s)
    (hb : ‖F x - G y‖ ≤ a) (ht : ‖F (x+s) - G (y+s)‖ ≤ a) :
    ‖slope F x s - slope G y s‖ ≤ (2 * a) / s := by
  rw [slope, slope, ← smul_sub, sub_sub_sub_comm,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hs.le
  exact (norm_sub_le ..).trans (by linarith)

theorem expect_inner_slope [NeZero n] (F : ℝ → Y) (x : ℝ) (v : Y)
    (Wn : W = n * h) :
    (𝔼 i : Fin n, ⟪slope F (x + i.val * h) h, v⟫) = ⟪slope F x W, v⟫ := by
  have step (i : ℕ) : ⟪slope F (x + i * h) h, v⟫ =
      h⁻¹ * (⟪F (x + (↑(i+1 : ℕ)) * h), v⟫ - ⟪F (x + i * h), v⟫) := by
    rw [slope, real_inner_smul_left, inner_sub_left, Nat.cast_add, Nat.cast_one]
    ring_nf
  rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin]
  simp_rw [step]
  rw [← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => ⟪F (x + ↑(i+1 : ℕ) * h), v⟫ - ⟪F (x + i * h), v⟫)]
  rw [Finset.sum_range_sub (fun i => ⟪F (x + i * h), v⟫), Nat.cast_zero, zero_mul, add_zero]
  rw [Wn, slope, real_inner_smul_left, inner_sub_left, mul_inv_rev]
  ring

def energy (m : ℕ) (F : ℝ → Y) (x h : ℝ) (u : Y) : ℝ :=
  𝔼 i : Fin m, ‖slope F (x + i.val * h) h - u‖ ^ 2

theorem energy_nonneg (F : ℝ → Y) (x h : ℝ) (u : Y) :
    0 ≤ energy m F x h u := Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem energy_formula [NeZero m] (F : ℝ → Y) (x : ℝ) (u : Y)
    (Wm : W = m * h) :
    energy m F x h u =
      (𝔼 i : Fin m, ‖slope F (x + i.val * h) h‖ ^ 2) -
      2 * ⟪slope F x W, u⟫ + ‖u‖ ^ 2 := by
  unfold energy
  simp_rw [norm_sub_sq_real]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    expect_inner_slope F _ _ Wm, Fintype.expect_const]

theorem energy_blocks [NeZero m] [NeZero n] (F : ℝ → Y) (u : Y)
    {P : ℝ} (Pm : P = m * h) (Wn : W = n * P) :
    (𝔼 j : Fin n, energy m F (j.val * P) h u) =
      (𝔼 j : Fin n, 𝔼 i : Fin m, ‖slope F (j.val * P + i.val * h) h‖ ^ 2)
      - 2 * ⟪slope F 0 W, u⟫ + ‖u‖ ^ 2 := by
  have hi := expect_inner_slope F 0 u Wn
  simp only [zero_add] at hi
  simp_rw [energy_formula F _ _ Pm]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect, hi,
    Fintype.expect_const]

theorem energy_bound [NeZero m] [NeZero n] (F : ℝ → Y) (u : Y)
    {P a : ℝ} (Pm : P = m * h) (Wn : W = n * P)
    (hu : ‖u‖ ≤ D) (ha : 0 ≤ a) (herr : ‖slope F 0 W - u‖ ≤ a) :
    (𝔼 j : Fin n, energy m F (j.val * P) h u) ≤
      (𝔼 j : Fin n, 𝔼 i : Fin m, ‖slope F (j.val * P + i.val * h) h‖ ^ 2)
      - ‖u‖ ^ 2 + 2 * a * D := by
  rw [energy_blocks F u Pm Wn]
  have h' := (abs_real_inner_le_norm (slope F 0 W - u) u).trans
    (mul_le_mul herr hu (norm_nonneg _) ha)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, abs_le] at h'
  linarith [h'.1]

theorem energy_avg [NeZero m] (F : ℝ → Y) (x h : ℝ) (u : Y) :
    (𝔼 i : Fin m, ‖slope F (x + i.val * h) h - u‖)^2 ≤ energy m F x h u := by
  have q := Finset.expect_mul_sq_le_sq_mul_sq univ
    (fun i : Fin m => ‖slope F (x + i.val * h) h - u‖) (fun _ => 1)
  simpa only [energy, one_pow, mul_one, Fintype.expect_const] using q

theorem drift_mesh [NeZero m] (F : ℝ → Y) (x : ℝ) (u : Y)
    (hpos : 0 < h) {l : ℕ} (hl : l ≤ m) :
    ‖F (x + l*h) - F x - (l*h) • u‖ ≤ (m*h) *
        (𝔼 i : Fin m, ‖slope F (x + i.val * h) h - u‖) := by
  let G (i : ℕ) := F (x + i*h) - (i*h) • u
  have hg (i : ℕ) : ‖G (i+1)-G i‖ = h * ‖slope F (x + i*h) h - u‖ := by
    have a : G (i+1) - G i = h • (slope F (x + i*h) h - u) := by
      dsimp [G, slope]
      rw [smul_sub, smul_inv_smul₀ hpos.ne', Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        ← add_assoc, add_smul]
      abel
    rw [a, norm_smul, Real.norm_of_nonneg hpos.le]
  have de : F (x + l*h) - F x - (l*h) • u = G l - G 0 := by
    simp only [G, Nat.cast_zero, zero_mul, zero_smul, add_zero]
    abel
  rw [de, ← sum_range_sub G l]
  refine (norm_sum_le ..).trans ?_
  simp_rw [hg]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hl) (fun _ _ _ => norm_nonneg _)) hpos.le).trans ?_
  rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => ‖slope F (x + i * h) h - u‖)]
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_of_eq
  field_simp

def SegLip (D W : ℝ) (f : ℝ → Y) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) W, ∀ y ∈ Icc (0 : ℝ) W, ‖f x - f y‖ ≤ D * |x-y|

theorem drift_le [NeZero m] {F : ℝ → Y} {u : Y} {x P t z : ℝ} (hs : SegLip D W F)
    (hu : ‖u‖ ≤ D) (hpos : 0 < h) (Pm : P = m * h) (hx : 0 ≤ x) (hx' : x+P ≤ W)
    (ht : 0 ≤ t) (he : P^2 * energy m F x h u ≤ t^2) (hz : z ∈ Icc x (x+P)) :
    ‖F z - F x - (z - x) • u‖ ≤ t + 2 * D * h := by
  let l := ⌊(z-x)/h⌋₊
  have hl : l ≤ m := Nat.floor_le_of_le
    ((div_le_iff₀ hpos).mpr (by linarith [hz.2]))
  have hzl : x + l*h ≤ z := by
    have := (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hz.1) hpos.le))
    change (l : ℝ) * h ≤ z - x at this
    linarith
  have hzu : z - (x+l*h) ≤ h := by
    have := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one ((z-x)/h))
    change z-x < ((l : ℝ)+1)*h at this
    nlinarith
  have hzW := hz.2.trans hx'
  have hzl0 : 0 ≤ x + l*h := by positivity
  have hF := hs z ⟨hzl0.trans hzl, hzW⟩ (x+l*h) ⟨hzl0, hzl.trans hzW⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hzl)] at hF
  have hz' : ‖F z - F (x+l*h) - (z - (x+l*h)) • u‖ ≤ 2 * D * h := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hzl)]
    have hd := (norm_nonneg u).trans hu
    linarith [mul_le_mul_of_nonneg_left hzu hd, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hzl)]
  have hd := drift_mesh F x u hpos hl
  rw [← Pm] at hd
  have hd' : ‖F (x + l*h) - F x - (l*h) • u‖ ≤ t := by
    refine hd.trans ?_
    apply le_of_sq_le_sq _ ht
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (energy_avg F x h u) (sq_nonneg P)).trans he
  have eq : F z - F x - (z - x) • u = (F (x + l*h) - F x - (l*h) • u) +
      (F z - F (x+l*h) - (z-(x+l*h)) • u) := by
    simp only [sub_smul, add_smul]
    abel
  rw [eq]
  exact (norm_add_le ..).trans (add_le_add hd' hz')

theorem band_bound {P : ℝ} (hp : 0 ≤ P) (Wn : W = n * P) (j : Fin n) :
    0 ≤ j.val * P ∧ j.val * P + P ≤ W := by
  refine ⟨by positivity, ?_⟩
  rw [Wn, ← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) hp

theorem in_band {P : ℝ} (hp : 0 ≤ P) (Wn : W = n * P) (j : Fin n)
    {x : ℝ} (hx : x ∈ Icc (j.val * P) (j.val * P + P)) : x ∈ Icc (0 : ℝ) W :=
  ⟨(band_bound hp Wn j).1.trans hx.1, hx.2.trans (band_bound hp Wn j).2⟩

theorem disp_le [NeZero m] {F G : ℝ → Y} {u : Y} {x P z w : ℝ} (hs : SegLip D W F)
    (hs' : SegLip D W G) (hu : ‖u‖ ≤ D) (hpos : 0 < h)
    (hsmall : D * h ≤ 1 / 1000) (Pm : P = m * h) (hx : 0 ≤ x) (hx' : x+P ≤ W)
    (he : P^2 * energy m F x h u ≤ (1 / 100)^2)
    (he' : P^2 * energy m G x h u ≤ (1 / 100)^2) (hz : z ∈ Icc x (x+P))
    (hw : w ∈ Icc x (x+P)) :
    ‖(F z - G z) - (F w - G w)‖ ≤ 1 / 4 := by
  have H (t : ℝ) (ht : t ∈ Icc x (x+P)) : ‖(F t - G t) - (F x - G x)‖ ≤ 1 / 8 := by
    have hf := drift_le hs hu hpos Pm hx hx' (by norm_num) he ht
    have hg := drift_le hs' hu hpos Pm hx hx' (by norm_num) he' ht
    rw [sub_sub_sub_comm, ← sub_sub_sub_cancel_right _ _ ((t-x) • u)]
    exact (norm_sub_le ..).trans (by linarith)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F x-G x) _).trans
  rw [norm_sub_rev (F x - G x)]
  linarith [H z hz, H w hw]
end Line

section Grids
variable {n : ℕ}

/-- A row of columns, with a finite law inherited from the next generation. -/
structure Sample where
  I : Type
  finite : Fintype I
  inhabited : Nonempty I
  x : I → ℝ

attribute [instance] Sample.finite Sample.inhabited

def Sample.within (μ : Sample) (W : ℝ) : Prop := ∀ i, μ.x i ∈ Icc 0 W

/-- Both axes of a grid. Units are chosen to make the normal displacement one.
The test uses n colors, period length P on the y-axis, P*V on the x-axis. -/
structure Grid (n : ℕ) where
  X : ℕ
  J : ℕ
  L : ℕ
  M : ℕ
  Xne : NeZero X
  Jne : NeZero J
  Lne : NeZero L
  Mne : NeZero M
  W : ℝ
  H : ℝ
  V : ℝ
  P : ℝ
  h : ℝ
  hw : 0 < W
  hh : 1 ≤ H
  hv : 1 ≤ V
  hp : 1 ≤ P
  hs : 0 < h
  hc : h ≤ 1
  period : P = n * 64
  cols : W = X * (P * V)
  rows : H = J * P
  xtile : P * V = L * h
  ytile : P = M * h

attribute [instance] Grid.Xne Grid.Jne Grid.Lne Grid.Mne

namespace Grid
variable (t : Grid n)

def xb (i : Fin t.X) : ℝ := i.val * (t.P * t.V)
def yb (j : Fin t.J) : ℝ := j.val * t.P
def xc (i : Fin t.X) (c : Fin n) : ℝ := t.xb i + c.val * (64 * t.V)
def yc (j : Fin t.J) (c : Fin n) : ℝ := t.yb j + c.val * 64
def xf (i : Fin t.X) (l : Fin t.L) : ℝ := t.xb i + l.val * t.h
def yf (j : Fin t.J) (m : Fin t.M) : ℝ := t.yb j + m.val * t.h
def pv : ℝ := t.P * t.V
theorem vp : 0 < t.V := lt_of_lt_of_le zero_lt_one t.hv
theorem pp : 0 < t.P := lt_of_lt_of_le zero_lt_one t.hp
theorem pvp : 0 < t.P * t.V := mul_pos t.pp t.vp
theorem hH : 0 < t.H := lt_of_lt_of_le zero_lt_one t.hh

theorem xbounds (i : Fin t.X) : 0 ≤ t.xb i ∧ t.xb i + t.P * t.V ≤ t.W :=
  band_bound t.pvp.le t.cols i

theorem ybounds (j : Fin t.J) : 0 ≤ t.yb j ∧ t.yb j + t.P ≤ t.H :=
  band_bound t.pp.le t.rows j

theorem xcolor (i : Fin t.X) (c : Fin n) :
    t.xb i ≤ t.xc i c ∧ t.xc i c + t.V ≤ t.xb i + t.P * t.V := by
  have hh := band_bound (show 0 ≤ 64*t.V by linarith [t.hv])
    (show t.P*t.V = n*(64*t.V) by rw [t.period, mul_assoc]) c
  unfold xc
  constructor <;> linarith [hh.1, hh.2, t.hv]

theorem ycolor (j : Fin t.J) (c : Fin n) :
    t.yb j ≤ t.yc j c ∧ t.yc j c + 1 ≤ t.yb j + t.P := by
  have hh := band_bound (by norm_num : (0:ℝ) ≤ 64) t.period c
  unfold yc
  constructor <;> linarith [hh.1, hh.2]

theorem xstrip (i : Fin t.X) (c : Fin n) :
    0 ≤ t.xc i c ∧ t.xc i c + t.V ≤ t.W :=
  ⟨(t.xbounds i).1.trans (t.xcolor i c).1, (t.xcolor i c).2.trans (t.xbounds i).2⟩

theorem ystrip (j : Fin t.J) (c : Fin n) :
    0 ≤ t.yc j c ∧ t.yc j c + 1 ≤ t.H :=
  ⟨(t.ybounds j).1.trans (t.ycolor j c).1, (t.ycolor j c).2.trans (t.ybounds j).2⟩

theorem xmesh (i : Fin t.X) (l : Fin t.L) :
    0 ≤ t.xf i l ∧ t.xf i l + t.h ≤ t.W := by
  have hl := band_bound t.hs.le t.xtile l
  unfold xf
  constructor <;> linarith [hl.1,hl.2,(t.xbounds i).1,(t.xbounds i).2]

theorem ymesh (j : Fin t.J) (m : Fin t.M) :
    0 ≤ t.yf j m ∧ t.yf j m + t.h ≤ t.H := by
  have hm := band_bound t.hs.le t.ytile m
  unfold yf
  constructor <;> linarith [hm.1,hm.2,(t.ybounds j).1,(t.ybounds j).2]

theorem xloc (i : Fin t.X) (c : Fin n) {r : ℝ} (hr : r ∈ Icc 0 t.V) :
    t.xc i c + r ∈ Icc (t.xb i) (t.xb i + t.P*t.V) := by
  constructor <;> linarith [(t.xcolor i c).1, (t.xcolor i c).2, hr.1, hr.2]

theorem xmem (i : Fin t.X) (c : Fin n) {r : ℝ} (hr : r ∈ Icc 0 t.V) :
    t.xc i c + r ∈ Icc 0 t.W := in_band t.pvp.le t.cols i (t.xloc i c hr)

theorem yloc (j : Fin t.J) (c : Fin n) :
    t.yc j c ∈ Icc (t.yb j) (t.yb j + t.P) :=
  ⟨(t.ycolor j c).1, by linarith [(t.ycolor j c).2]⟩

theorem ymem (j : Fin t.J) (c : Fin n) :
    t.yc j c ∈ Icc 0 t.H := in_band t.pp.le t.rows j (t.yloc j c)

def liftLaw (μ : Sample) : Sample where
  I := Fin t.X × Fin n × μ.I
  finite := inferInstance
  inhabited := by
    have : n ≠ 0 := by intro h; have h0 : (n : ℝ) = 0 := Nat.cast_eq_zero.mpr h; linarith [t.hp,t.period]
    let _ : NeZero n := ⟨this⟩
    infer_instance
  x i := t.xc i.1 i.2.1 + μ.x i.2.2

theorem within {μ : Sample} (hμ : μ.within t.V) : (t.liftLaw μ).within t.W := by
  rintro ⟨i,c,w⟩
  exact t.xmem i c (hμ w)

end Grid
end Grids

section Averages
variable {n : ℕ} [NeZero n]
variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    [Nonempty I] [Nonempty J] [Nonempty U]

omit [Nonempty I] [Nonempty J] in
theorem av_prod (f : I × J → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa only [Finset.univ_product_univ] using Finset.expect_product univ univ f

theorem av_component {f : Fin n → Bool → ℝ} (h0 : ∀ c b, 0 ≤ f c b)
    (c : Fin n) (b : Bool) :
    f c b ≤ n * (𝔼 i, (f i false + f i true)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hf : f c b ≤ f c false + f c true := by
    cases b <;> linarith [h0 c true,h0 c false]
  rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin, mul_div_cancel₀ _ hn.ne']
  exact hf.trans (Finset.single_le_sum
    (f := fun i => f i false + f i true)
    (fun i _ => add_nonneg (h0 i false) (h0 i true)) (mem_univ _))

theorem choose_block (R : I → J → Fin n → Bool → ℝ)
    (S : I → Fin n → U → J → Bool → ℝ) {e : ℝ}
    (hn : ∀ i j c b, 0 ≤ R i j c b)
    (hn' : ∀ i c w j b, 0 ≤ S i c w j b)
    (hr : ∀ j c b, (𝔼 i, R i j c b) ≤ 2*e)
    (hs : ∀ b, (𝔼 i, 𝔼 c, 𝔼 w, 𝔼 j, S i c w j b) ≤ 4*e) :
    ∃ i j w, (∀ c b, R i j c b ≤ n * (12*e)) ∧
             (∀ c b, S i c w j b ≤ n * (12*e)) := by
  let r i j := 𝔼 c, (R i j c false + R i j c true)
  let s i j w := 𝔼 c, (S i c w j false + S i c w j true)
  have h1 : (𝔼 i, 𝔼 w : U, 𝔼 j, r i j) ≤ 4*e := by
    simp only [Fintype.expect_const]
    rw [Finset.expect_comm]
    apply Finset.expect_le univ_nonempty
    intro j _
    unfold r
    rw [Finset.expect_comm]
    apply Finset.expect_le univ_nonempty
    intro c _
    rw [Finset.expect_add_distrib]
    linarith [hr j c false, hr j c true]
  have h2 : (𝔼 i, 𝔼 w, 𝔼 j, s i j w) ≤ 8*e := by
    have h3 : ∀ i, (𝔼 w, 𝔼 j, s i j w) =
        𝔼 c, 𝔼 w, 𝔼 j, (S i c w j false + S i c w j true) := by
      intro i
      unfold s
      simp_rw [Finset.expect_comm (univ : Finset J) (univ : Finset (Fin n))]
      rw [Finset.expect_comm (univ : Finset U)]
    simp_rw [h3,Finset.expect_add_distrib]
    linarith [hs false, hs true]
  have htot : (𝔼 i, 𝔼 w, 𝔼 j, (r i j + s i j w)) ≤ 12*e := by
    simp_rw [Finset.expect_add_distrib]
    linarith
  obtain ⟨i, _, hi⟩ := exists_le_of_expect_le univ_nonempty htot
  obtain ⟨w, _, hw⟩ := exists_le_of_expect_le univ_nonempty hi
  obtain ⟨j, _, hj⟩ := exists_le_of_expect_le univ_nonempty hw
  have hr0 : 0 ≤ r i j := Finset.expect_nonneg fun c _ =>
    add_nonneg (hn ..) (hn ..)
  have hs0 : 0 ≤ s i j w := Finset.expect_nonneg fun c _ =>
    add_nonneg (hn' ..) (hn' ..)
  refine ⟨i,j,w, fun c b => (av_component (hn i j) c b).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (show r i j ≤ 12*e by linarith) (Nat.cast_nonneg _)
  · intro c b
    exact (av_component (f := fun k => S i k w j) (fun k => hn' i k w j) c b).trans
      (mul_le_mul_of_nonneg_left (show s i j w ≤ 12*e by linarith) (Nat.cast_nonneg _))
end Averages

section Test
variable {n : ℕ}

abbrev Panel (Y : Type) := ℝ → ℝ → Y
abbrev Lifts (n : ℕ) (Y : Type) := Bool → Fin n → Panel Y

def hor (F : Panel Y) (x y w : ℝ) : Y := slope (fun a => F a y) x w
def ver (F : Panel Y) (x y h : ℝ) : Y := slope (F x) y h

def transverse (F : Panel Y) (x y h : ℝ) (μ : Sample) : ℝ :=
  𝔼 z : μ.I, ‖ver F (x+μ.x z) y h‖^2

def horizontal (W : ℝ) (F : Panel Y) : ℝ := ‖hor F 0 0 W‖^2

def vertical (H : ℝ) (F : Panel Y) (μ : Sample) : ℝ :=
  transverse F 0 0 H μ

def PanelLip (D W H : ℝ) (F : Panel Y) : Prop :=
  (∀ y ∈ Icc 0 H, SegLip D W (fun x => F x y)) ∧
  (∀ x ∈ Icc 0 W, SegLip D H (F x))

theorem seg_slope {D W x s : ℝ} {F : ℝ → Y} (hs : SegLip D W F)
    (hs' : 0 < s) (hx : 0 ≤ x) (he : x+s ≤ W) : ‖slope F x s‖ ≤ D := by
  apply slope_le hs'
  have h1 := hs (x+s) ⟨by linarith, he⟩ x ⟨hx, by linarith⟩
  simpa only [add_sub_cancel_left,abs_of_pos hs'] using h1

theorem panel_hor {D W H : ℝ} {F : Panel Y} (hF : PanelLip D W H F)
    (hw : 0 < W) (hh : 0 ≤ H) : ‖hor F 0 0 W‖ ≤ D :=
  seg_slope (hF.1 0 ⟨le_rfl,hh⟩) hw le_rfl (by simp)

theorem panel_ver {D W H x : ℝ} {F : Panel Y} (hF : PanelLip D W H F)
    (hh : 0 < H) (hx : x ∈ Icc 0 W) : ‖ver F x 0 H‖ ≤ D :=
  seg_slope (hF.2 x hx) hh le_rfl (by simp)

theorem panel_vertical {D W H : ℝ} {F : Panel Y} {μ : Sample}
    (hF : PanelLip D W H F) (hh : 0 < H) (hμ : μ.within W) :
    vertical H F μ ≤ D^2 := by
  apply Finset.expect_le univ_nonempty
  intro z _
  exact pow_le_pow_left₀ (norm_nonneg _) (panel_ver hF hh (by simpa using hμ z)) _

theorem trans_nonneg (F : Panel Y) (x y h : ℝ) (μ : Sample) :
    0 ≤ transverse F x y h μ := Finset.expect_nonneg fun _ _ => sq_nonneg _

structure TestData (t : Grid n) (D : ℝ) (F : Panel Y) (g : Lifts n Y) : Prop where
  lip : PanelLip D t.W t.H F
  row : ∀ (j : Fin t.J) c b, SegLip D t.W (fun x => g b c x (t.yc j c))
  col : ∀ (i : Fin t.X) c b, ∀ x ∈ Icc (t.xc i c) (t.xc i c+t.V),
    SegLip D t.H (g b c x)
  nearRow : ∀ (j : Fin t.J) c b, ∀ x ∈ Icc 0 t.W,
    ‖g b c x (t.yc j c) - F x (t.yc j c)‖ ≤ D
  nearCol : ∀ (i : Fin t.X) c b, ∀ x ∈ Icc (t.xc i c) (t.xc i c+t.V),
    ∀ y ∈ Icc 0 t.H, ‖g b c x y - F x y‖ ≤ D
  common : ∀ c c', g false c = g false c'
  sep : ∀ (i : Fin t.X) (j : Fin t.J) c c', c ≠ c' →
    ∀ x ∈ Icc (t.xc i c') (t.xc i c'+t.V),
      1 ≤ ‖g true c x (t.yc j c) - g true c' x (t.yc j c)‖

structure Sizes (t : Grid n) (D e C : ℝ) : Prop where
  hd : 1 ≤ D
  he : 0 < e
  err : t.P^2 * (n * (12*e)) ≤ (1/100)^2
  mesh : D * t.h ≤ 1 / 1000
  wide : 2 * (2 * (D * (t.H + 1)) / t.W) * D ≤ e / t.V^2
  tall : 2 * (2 * D / t.H) * D ≤ e
  loss : 4 * D * (D*(t.H+2) + t.P*D + 1) ≤ C

namespace Grid
variable (t : Grid n)

def hcost (F : Panel Y) (g : Lifts n Y) (i : Fin t.X) (j : Fin t.J)
    (c : Fin n) (b : Bool) : ℝ :=
  t.V^2 * energy t.L (fun x => g b c x (t.yc j c)) (t.xb i) t.h (hor F 0 0 t.W)

def vcost (F : Panel Y) (g : Lifts n Y) (μ : Sample) (i : Fin t.X)
    (c : Fin n) (w : μ.I) (j : Fin t.J) (b : Bool) : ℝ :=
  let x := t.xc i c + μ.x w
  energy t.M (g b c x) (t.yb j) t.h (ver F x 0 t.H)

def HGain (e : ℝ) (F : Panel Y) (g : Lifts n Y) : Prop :=
  ∃ j c b i l, horizontal t.W F + e / t.V^2 ≤
    ‖hor (g b c) (t.xf i l) (t.yc j c) t.h‖^2

def VGain (e C : ℝ) (F : Panel Y) (g : Lifts n Y) (μ : Sample) : Prop :=
  ∃ i c b j m,
    horizontal t.W F - C / t.V ≤ ‖hor (g b c) (t.xc i c) (t.yf j m) t.V‖^2 ∧
    vertical t.H F (t.liftLaw μ) + e ≤ transverse (g b c) (t.xc i c) (t.yf j m) t.h μ

end Grid

variable {D e C : ℝ} {t : Grid n} {F : Panel Y} {g : Lifts n Y}

namespace TestData
omit [InnerProductSpace ℝ Y] in
theorem row_base (data : TestData t D F g)
    (j : Fin t.J) (c : Fin n) (b : Bool) {x : ℝ} (hx : x ∈ Icc 0 t.W) :
    ‖g b c x (t.yc j c) - F x 0‖ ≤ D*(t.H+1) := by
  have hy := t.ymem j c
  have h := data.lip.2 _ hx _ hy 0 ⟨le_rfl, by linarith [t.hh]⟩
  rw [sub_zero,abs_of_nonneg hy.1] at h
  have h0 : 0 ≤ D := (norm_nonneg _).trans (data.nearRow j c b _ hx)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F x (t.yc j c)) _).trans ?_
  linarith [data.nearRow j c b _ hx, mul_le_mul_of_nonneg_left hy.2 h0]

omit [InnerProductSpace ℝ Y] in
theorem row_col (data : TestData t D F g)
    (j : Fin t.J) (d : Fin n) (i : Fin t.X) (c : Fin n) (b : Bool)
    {x y : ℝ} (hx : x ∈ Icc (t.xc i c) (t.xc i c + t.V)) (hy : y ∈ Icc 0 t.H) :
    ‖g false d x (t.yc j d) - g b c x y‖ ≤ D*(t.H+2) := by
  have hz := t.ymem j d
  have hx' : x ∈ Icc 0 t.W :=
    ⟨(t.xstrip i c).1.trans hx.1,hx.2.trans (t.xstrip i c).2⟩
  have h := data.lip.2 _ hx' _ hz _ hy
  have hnear := data.nearRow j d false _ hx'
  have h0 : 0 ≤ D := (norm_nonneg _).trans hnear
  have habs : |t.yc j d - y| ≤ t.H := by
    rw [abs_le]
    constructor <;> linarith [hz.1,hz.2,hy.1,hy.2]
  have hnear' := data.nearCol i c b _ hx _ hy
  rw [norm_sub_rev] at hnear'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F x (t.yc j d)) _).trans ?_
  have := norm_sub_le_norm_sub_add_norm_sub (F x (t.yc j d)) (F x y) (g b c x y)
  linarith [mul_le_mul_of_nonneg_left habs h0]

theorem hcost_bound (data : TestData t D F g) (par : Sizes t D e C)
    (hno : ¬t.HGain e F g) (j : Fin t.J) (c : Fin n) (b : Bool) :
    (𝔼 i, t.hcost F g i j c b) ≤ 2*e := by
  let R x := g b c x (t.yc j c)
  have hu := panel_hor data.lip t.hw t.hH.le
  have hs : ‖slope R 0 t.W - hor F 0 0 t.W‖ ≤ 2*(D*(t.H+1))/t.W := by
    apply slope_sub t.hw
    · exact data.row_base j c b ⟨le_rfl, t.hw.le⟩
    · exact data.row_base j c b (by simp [t.hw.le])
  have he := energy_bound R _ t.xtile t.cols hu
    (div_nonneg (by nlinarith [par.hd, t.hh]) t.hw.le) hs
  have hc : (𝔼 i : Fin t.X, 𝔼 l : Fin t.L, ‖slope R (i.val * (t.P*t.V) + l.val * t.h) t.h‖^2)
      ≤ ‖hor F 0 0 t.W‖^2 + e / t.V^2 := by
    apply Finset.expect_le univ_nonempty
    intro i _
    apply Finset.expect_le univ_nonempty
    intro l _
    exact le_of_not_ge fun h => hno ⟨j,c,b,i,l,h⟩
  have hh : (𝔼 i : Fin t.X, energy t.L R (i.val * (t.P*t.V)) t.h (hor F 0 0 t.W)) ≤
      2*e / t.V^2 := by
    rw [mul_div_assoc]
    linarith [par.wide]
  unfold Grid.hcost
  rw [← Finset.mul_expect, mul_comm]
  exact (le_div_iff₀ (pow_pos t.vp _)).mp hh

theorem hcost_nonneg (i : Fin t.X) (j : Fin t.J) (c : Fin n) (b : Bool) :
    0 ≤ t.hcost F g i j c b :=
  mul_nonneg (sq_nonneg _) (energy_nonneg ..)

theorem vcost_nonneg {μ : Sample} (i : Fin t.X) (c : Fin n) (w : μ.I) (j : Fin t.J) (b : Bool) :
    0 ≤ t.vcost F g μ i c w j b := energy_nonneg ..

theorem test_contradiction {μ : Sample} [NeZero n] (data : TestData t D F g)
    (par : Sizes t D e C) (pack : NoPack Y D n) (hμ : μ.within t.V)
    (hr : ∀ j c b, (𝔼 i, t.hcost F g i j c b) ≤ 2*e)
    (hs : ∀ b, (𝔼 i, 𝔼 c, 𝔼 w, 𝔼 j, t.vcost F g μ i c w j b) ≤ 4*e) : False := by
  obtain ⟨i,j,w,r,s⟩ := choose_block _ _ hcost_nonneg vcost_nonneg hr hs
  let x (c : Fin n) := t.xc i c + μ.x w
  have hxx (c : Fin n) : x c ∈ Icc (t.xc i c) (t.xc i c+t.V) := by
    dsimp [x]
    constructor <;> linarith [(hμ w).1, (hμ w).2]
  have hx (c : Fin n) := t.xloc i c (hμ w)
  have hw (c : Fin n) := t.xmem i c (hμ w)
  have hg1 (c : Fin n) (b : Bool) :
      (t.P * t.V)^2 * energy t.L (fun z => g b c z (t.yc j c)) (t.xb i) t.h (hor F 0 0 t.W)
        ≤ (1/100)^2 := by
    rw [mul_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (r c b) (sq_nonneg t.P)).trans par.err
  have hg2 (c : Fin n) (b : Bool) :
      t.P^2 * energy t.M (g b c (x c)) (t.yb j) t.h (ver F (x c) 0 t.H) ≤ (1/100)^2 :=
    (mul_le_mul_of_nonneg_left (s c b) (sq_nonneg t.P)).trans par.err
  let R c d := g true c (x d) (t.yc j c) - g false c (x d) (t.yc j c)
  let S c d := g true c (x c) (t.yc j d) - g false c (x c) (t.yc j d)
  apply crossing pack R S (fun _ => rfl)
  · intro c
    unfold R
    have hc := data.nearRow j c false _ (hw c)
    rw [norm_sub_rev] at hc
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F (x c) (t.yc j c)) _).trans
      (by unfold x; linarith [data.nearRow j c true _ (hw c)])
  · intro c d hd
    dsimp [R,S]
    rw [data.common c d, sub_sub_sub_cancel_right]
    exact data.sep i j c d hd _ (hxx d)
  · intro c d
    exact disp_le (data.row j c true) (data.row j c false)
      (panel_hor data.lip t.hw t.hH.le) t.hs par.mesh t.xtile
      (t.xbounds i).1 (t.xbounds i).2 (hg1 c true) (hg1 c false) (hx d) (hx c)
  · intro c d
    exact disp_le (data.col i c true _ (hxx c)) (data.col i c false _ (hxx c))
      (panel_ver data.lip t.hH (hw c)) t.hs par.mesh t.ytile
      (t.ybounds j).1 (t.ybounds j).2 (hg2 c true) (hg2 c false)
      (t.yloc j d) (t.yloc j c)

theorem nearly_retain (data : TestData t D F g) (par : Sizes t D e C)
    (i : Fin t.X) (d : Fin n) (r : Fin t.J) (good : t.hcost F g i r d false ≤ D^2)
    (c : Fin n) (b : Bool) {y : ℝ} (hy : y ∈ Icc 0 t.H) :
    horizontal t.W F - C / t.V ≤ ‖hor (g b c) (t.xc i c) y t.V‖^2 := by
  let R x := g false d x (t.yc r d)
  let u := hor F 0 0 t.W
  let x := t.xc i c
  have hD : 0 ≤ D := by linarith [par.hd]
  have hD' : ‖u‖ ≤ D := panel_hor data.lip t.hw t.hH.le
  have he : (t.P*t.V)^2 * energy t.L R (t.xb i) t.h u ≤ (t.P*D)^2 := by
    rw [mul_pow,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left good (sq_nonneg _)
  let B := D * (t.H+2) + t.P*D + 1
  have H (z : ℝ) (hz : z ∈ Icc x (x+t.V)) :
      ‖g b c z y - R (t.xb i) - (z-t.xb i) • u‖ ≤ B := by
    have hz' : z ∈ Icc (t.xb i) (t.xb i+t.P*t.V) :=
      ⟨(t.xcolor i c).1.trans hz.1, hz.2.trans (t.xcolor i c).2⟩
    have a := drift_le (data.row r d false) hD' t.hs t.xtile
      (t.xbounds i).1 (t.xbounds i).2 (mul_nonneg t.pp.le hD) he hz'
    have k := data.row_col r d i c b hz hy
    rw [norm_sub_rev] at k
    rw [sub_sub] at a ⊢
    refine (norm_sub_le_norm_sub_add_norm_sub _ (R z) _).trans ?_
    dsimp [B,R] at *
    linarith [par.mesh]
  have h1 := H x ⟨le_rfl, by linarith [t.vp]⟩
  have h2 := H (x+t.V) ⟨by linarith [t.vp],le_rfl⟩
  let v := hor (g b c) x y t.V
  have hv : ‖v-u‖ ≤ (2*B)/t.V := by
    rw [le_div_iff₀ t.vp, mul_comm, ← Real.norm_of_nonneg t.vp.le, ← norm_smul]
    have eq : t.V • (v-u) =
        (g b c (x+t.V) y - R (t.xb i) - (x+t.V-t.xb i) • u) -
        (g b c x y - R (t.xb i) - (x-t.xb i) • u) := by
      dsimp [v,hor,slope]
      rw [smul_sub,smul_inv_smul₀ t.vp.ne']
      simp only [sub_smul,add_smul]
      abel
    rw [eq]
    exact (norm_sub_le ..).trans (by linarith)
  have h1' := (abs_real_inner_le_norm (v-u) u).trans
    (mul_le_mul hv hD' (norm_nonneg _) ((norm_nonneg _).trans hv))
  have hC : 2 * ((2*B)/t.V * D) ≤ C / t.V := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by unfold B; linarith [par.loss]) t.vp.le
  have hid : ‖v‖^2 = ‖v-u‖^2 + 2 * ⟪v-u,u⟫ + ‖u‖^2 := by
    rw [← norm_add_sq_real, sub_add_cancel]
  change ‖u‖^2 - C / t.V ≤ ‖v‖^2
  linarith [sq_nonneg ‖v-u‖, (abs_le.mp h1').1]

theorem child_trans_le {μ : Sample} (data : TestData t D F g)
    (par : Sizes t D e C) (hμ : μ.within t.V)
    (no : ¬t.VGain e C F g μ)
    (r : Fin t.J) (d : Fin n) (i : Fin t.X) (c : Fin n) (b : Bool)
    (j : Fin t.J) (m : Fin t.M) :
    transverse (g b c) (t.xc i c) (t.yf j m) t.h μ ≤
       vertical t.H F (t.liftLaw μ) + e + t.hcost F g i r d false := by
  by_cases good : t.hcost F g i r d false ≤ D^2
  · have hy : t.yf j m ∈ Icc 0 t.H :=
      ⟨(t.ymesh j m).1,by linarith [(t.ymesh j m).2,t.hs]⟩
    have hr := data.nearly_retain par i d r good c b hy
    exact (le_of_not_ge fun h => no ⟨i,c,b,j,m,hr,h⟩).trans
      (le_add_of_nonneg_right (hcost_nonneg ..))
  · have h0 : 0 ≤ vertical t.H F (t.liftLaw μ) := trans_nonneg ..
    apply Finset.expect_le univ_nonempty
    intro w _
    have hx : t.xc i c + μ.x w ∈ Icc (t.xc i c) (t.xc i c+t.V) := by
      constructor <;> linarith [(hμ w).1,(hμ w).2]
    have hz := seg_slope (data.col i c b _ hx) t.hs (t.ymesh j m).1 (t.ymesh j m).2
    exact (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by linarith [par.he])

theorem vcost_column {μ : Sample} (data : TestData t D F g)
    (par : Sizes t D e C) (hμ : μ.within t.V)
    (no : ¬t.VGain e C F g μ) (r : Fin t.J) (d : Fin n)
    (i : Fin t.X) (c : Fin n) (b : Bool) :
    (𝔼 w, 𝔼 j, t.vcost F g μ i c w j b) ≤ vertical t.H F (t.liftLaw μ) + 2*e +
      t.hcost F g i r d false - transverse F (t.xc i c) 0 t.H μ := by
  let A w j m := ‖ver (g b c) (t.xc i c + μ.x w) (t.yf j m) t.h‖^2
  let B w := ‖ver F (t.xc i c + μ.x w) 0 t.H‖^2
  have hc (w : μ.I) : (𝔼 j, t.vcost F g μ i c w j b) ≤
      (𝔼 j, 𝔼 m, A w j m) - B w + e := by
    let x := t.xc i c + μ.x w
    have hx : x ∈ Icc (t.xc i c) (t.xc i c+t.V) := by
      unfold x
      constructor <;> linarith [(hμ w).1,(hμ w).2]
    have hD : 0 ≤ D := by linarith [par.hd]
    have hs : ‖slope (g b c x) 0 t.H - ver F x 0 t.H‖ ≤ 2 * D / t.H := by
      apply slope_sub t.hH
      · exact data.nearCol i c b x hx _ ⟨le_rfl,t.hH.le⟩
      · exact data.nearCol i c b x hx _ (by simp [t.hH.le])
    have hu : ‖ver F x 0 t.H‖ ≤ D := panel_ver data.lip t.hH (t.xmem i c (hμ w))
    exact (energy_bound _ _ t.ytile t.rows hu (div_nonneg (by positivity) t.hH.le) hs).trans
      (add_le_add le_rfl par.tall)
  refine (Finset.expect_le_expect (s:=univ) (fun w _ => hc w)).trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.expect_sub_distrib]
  have H : (𝔼 w, 𝔼 j, 𝔼 m, A w j m) ≤ vertical t.H F (t.liftLaw μ) +
      e + t.hcost F g i r d false := by
    rw [Finset.expect_comm]
    apply Finset.expect_le univ_nonempty
    intro j _
    rw [Finset.expect_comm]
    apply Finset.expect_le univ_nonempty
    intro m _
    exact data.child_trans_le par hμ no r d i c b j m
  change (𝔼 w, 𝔼 j, 𝔼 m, A w j m) - transverse F (t.xc i c) 0 t.H μ + e ≤ _
  linarith

theorem liftLaw_trans [NeZero n] (μ : Sample) (t : Grid n) (F : Panel Y) :
    vertical t.H F (t.liftLaw μ) = 𝔼 i, 𝔼 c, transverse F (t.xc i c) 0 t.H μ := by
  change (𝔼 p : Fin t.X × Fin n × μ.I, ‖ver F (0 + (t.xc p.1 p.2.1 + μ.x p.2.2)) 0 t.H‖^2) = _
  rw [av_prod]
  simp_rw [av_prod (J:=μ.I) (I:=Fin n), zero_add]
  rfl

theorem vcost_bound {μ : Sample} [NeZero n] (data : TestData t D F g)
    (par : Sizes t D e C) (hμ : μ.within t.V)
    (no : ¬t.VGain e C F g μ) (no' : ¬t.HGain e F g) (b : Bool) :
    (𝔼 i, 𝔼 c, 𝔼 w, 𝔼 j, t.vcost F g μ i c w j b) ≤ 4*e := by
  have H := data.hcost_bound par no' 0 0 false
  refine (Finset.expect_le_expect (s:=univ) (fun i _ =>
    Finset.expect_le_expect (s:=univ) (fun c _ =>
      data.vcost_column par hμ no 0 0 i c b))).trans ?_
  simp_rw [Finset.expect_sub_distrib, Fintype.expect_const]
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← liftLaw_trans]
  linarith

/-- The finite stretch dichotomy. Nothing is assumed about the hypothetical map
except its metric bounds on the grid, unshifted base and paired copies. -/
theorem one_step {μ : Sample} [NeZero n] (data : TestData t D F g)
    (par : Sizes t D e C) (pack : NoPack Y D n) (hμ : μ.within t.V) :
    t.HGain e F g ∨ t.VGain e C F g μ := by
  by_cases no' : t.HGain e F g
  · exact Or.inl no'
  right
  by_contra no
  exact test_contradiction data par pack hμ (data.hcost_bound par no')
    (data.vcost_bound par hμ no no')

end TestData
end Test

end FlatDisks
