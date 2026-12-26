import IU17141.Common
import Mathlib.Data.Int.Log
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dyadic squares and disk packings, following planar-bounded-hosts.tex, lines 64–92. -/
noncomputable section

namespace PlanarHost
universe u

/-- Integer level and two grid coordinates. -/
abbrev Address := ℤ × ℤ × ℤ

namespace Dyadic

def side (k : ℤ) : ℝ := (2 : ℝ) ^ k

theorem side_pos (k : ℤ) : 0 < side k := zpow_pos (by norm_num) k

theorem side_mono : Monotone side := zpow_right_mono₀ (by norm_num)

def corner (k n : ℤ) : ℝ := (n : ℝ) * side k

def cell (k : ℤ) (x : ℝ) : ℤ := ⌊x / side k⌋

theorem in_cell (k : ℤ) (x : ℝ) :
    corner k (cell k x) ≤ x ∧ x < corner k (cell k x) + side k := by
  refine ⟨(le_div_iff₀ (side_pos k)).mp (Int.floor_le _), ?_⟩
  have h := (div_lt_iff₀ (side_pos k)).mp (Int.lt_floor_add_one (x / side k))
  rwa [add_mul, one_mul] at h

/-- The two corner inequalities are the coordinate form of the sup norm bound. -/
def graph (K : ℕ) : SimpleGraph Address where
  Adj a b := a ≠ b ∧ |a.1 - b.1| ≤ (K : ℤ) ∧
    |corner a.1 a.2.1 - corner b.1 b.2.1| ≤ 8 * side (max a.1 b.1) ∧
    |corner a.1 a.2.2 - corner b.1 b.2.2| ≤ 8 * side (max a.1 b.1)
  symm := by
    constructor
    intro a b h
    refine ⟨h.1.symm, ?_, ?_, ?_⟩
    · rw [abs_sub_comm]
      exact h.2.1
    · rw [abs_sub_comm, max_comm]
      exact h.2.2.1
    · rw [abs_sub_comm, max_comm]
      exact h.2.2.2
  loopless := ⟨fun _ h => h.1 rfl⟩

private def interval (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

private theorem card_interval (n : ℕ) : (interval n).card = 2*n + 1 := by
  rw [interval, Int.card_Icc]
  omega

private theorem nearby {K : ℕ} {k l n : ℤ} {x : ℝ} (hkl : |k - l| ≤ (K : ℤ))
    (h : |x - corner l n| ≤ 8 * side (max k l)) :
    n - cell l x ∈ interval (8*2^K+1) := by
  have h' : max k l ≤ l + K := by
    obtain ⟨_, hi⟩ := abs_le.mp hkl
    omega
  have hu : side (max k l) ≤ side l * 2^K := by
    have t := side_mono h'
    unfold side at *
    rwa [zpow_add₀ (by norm_num), zpow_natCast] at t
  obtain ⟨hl, hh⟩ := abs_le.mp h
  unfold corner at hl hh
  have p := side_pos l
  have a : (n : ℝ) - 8 * 2^K ≤ x / side l := by
    apply (le_div_iff₀ p).mpr
    linarith
  have b : x / side l ≤ (n : ℝ) + 8 * 2^K := by
    apply (div_le_iff₀ p).mpr
    linarith
  rw [interval, Finset.mem_Icc, cell]
  constructor
  · have z : (⌊x / side l⌋ : ℝ) ≤ n + 8*2^K + 1 := by
      linarith [Int.floor_le (x / side l)]
    have z' : ⌊x / side l⌋ ≤ n + ((8*2^K+1 : ℕ) : ℤ) := by
      push_cast
      exact_mod_cast (show (⌊x / side l⌋ : ℝ) ≤ n + (8*2^K + 1) by linarith)
    omega
  · have z : (n : ℝ) ≤ ⌊x / side l⌋ + (8*2^K+1) := by
      linarith [Int.lt_floor_add_one (x / side l)]
    have z' : n ≤ ⌊x / side l⌋ + ((8*2^K+1 : ℕ) : ℤ) := by
      push_cast
      exact_mod_cast z
    omega

private def translate (a t : Address) : Address :=
  let l := a.1 + t.1
  (l, cell l (corner a.1 a.2.1) + t.2.1, cell l (corner a.1 a.2.2) + t.2.2)

def degreeBound (K : ℕ) := (2*K+1) * (16*2^K+3)^2

theorem graph_bound (K : ℕ) : Bounded (graph K) (degreeBound K) := by
  classical
  intro a
  let box := interval K ×ˢ interval (8*2^K+1) ×ˢ interval (8*2^K+1)
  refine ⟨(box.image (translate a)).filter ((graph K).Adj a), ?_, ?_⟩
  · intro b
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    refine Finset.mem_image.mpr ⟨(b.1 - a.1, b.2.1 - cell b.1 (corner a.1 a.2.1),
      b.2.2 - cell b.1 (corner a.1 a.2.2)), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr
        ⟨nearby h.2.1 h.2.2.1, nearby h.2.1 h.2.2.2⟩⟩
      rw [interval, Finset.mem_Icc]
      obtain ⟨lo, hi⟩ := abs_le.mp h.2.1
      dsimp
      omega
    · simp [translate]
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    simp only [box, Finset.card_product, card_interval, degreeBound]
    exact le_of_eq (by ring)

/-- The integer level of a disk, and the allowed level gap for a ratio bound. -/
def level (r : ℝ) : ℤ := Int.log 2 r

def gap (C : ℝ) : ℕ := (1 + Int.clog 2 C).toNat

theorem gap_eq {C : ℝ} (h : 1 ≤ C) : (gap C : ℤ) = 1 + Int.clog 2 C := by
  unfold gap
  rw [Int.clog_of_one_le_right 2 h]
  omega

theorem side_le {r : ℝ} (hr : 0 < r) : side (level r) ≤ r := by
  simpa only [side, level, Nat.cast_ofNat] using Int.zpow_log_le_self (b := 2) (by decide) hr

theorem lt_twice_side (r : ℝ) : r < 2 * side (level r) := by
  simpa only [side, level, Nat.cast_ofNat, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_one, mul_comm] using Int.lt_zpow_succ_log_self (b := 2) (by decide) r

private theorem level_le {C r s : ℝ} (hc1 : 1 ≤ C) (hr : 0 < r) (hs : 0 < s) (hc : r ≤ C * s) :
    level r ≤ level s + (gap C : ℤ) := by
  have h : C ≤ side (Int.clog 2 C) := by
    simpa only [side, Nat.cast_ofNat] using Int.self_le_zpow_clog (b := 2) (by decide) C
  apply (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).le_iff_le.mp
  change side _ ≤ side _
  calc
    side (level r) ≤ r := side_le hr
    _ ≤ C * s := hc
    _ ≤ side (Int.clog 2 C) * (2 * side (level s)) :=
      mul_le_mul h (lt_twice_side s).le hs.le (side_pos _).le
    _ = side (level s + (1 + Int.clog 2 C)) := by
      simp only [side, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    _ = _ := by rw [gap_eq hc1]

def locate (x y r : ℝ) : Address :=
  (level r, cell (level r) x, cell (level r) y)

private theorem same_cell {k : ℤ} {x y : ℝ} (h : cell k x = cell k y) :
    (x - y)^2 < (side k)^2 := by
  obtain ⟨ha, hb⟩ := in_cell k x
  rw [h] at ha hb
  obtain ⟨hc, hd⟩ := in_cell k y
  exact sq_lt_sq' (by linarith) (by linarith)

theorem separate {x y z w r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : (r+s)^2 ≤ (x-z)^2 + (y-w)^2) :
    locate x y r ≠ locate z w s := by
  intro he
  have hk : level r = level s := congrArg Prod.fst he
  have hx : cell (level r) x = cell (level s) z := congrArg (fun a : Address => a.2.1) he
  have hy : cell (level r) y = cell (level s) w := congrArg (fun a : Address => a.2.2) he
  have hl := side_le hr
  rw [hk] at hx hy hl
  have hh : (2 * side (level s))^2 ≤ (r+s)^2 :=
    pow_le_pow_left₀ (by linarith [side_pos (level s)]) (by linarith [side_le hs]) 2
  nlinarith [same_cell hx, same_cell hy, sq_nonneg (side (level s))]

private theorem close_corners {x z r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : (x-z)^2 ≤ (r+s)^2) :
    |corner (level r) (cell (level r) x) - corner (level s) (cell (level s) z)| ≤
      8 * side (max (level r) (level s)) := by
  obtain ⟨a,b⟩ := in_cell (level r) x
  obtain ⟨c,d⟩ := in_cell (level s) z
  obtain ⟨lo,hi⟩ := abs_le_of_sq_le_sq' h (by positivity)
  have u := side_mono (le_max_left (level r) (level s))
  have v := side_mono (le_max_right (level r) (level s))
  apply abs_le.mpr
  constructor <;> linarith [lt_twice_side r, lt_twice_side s]

theorem adjacent {x y z w r s C : ℝ} (hc1 : 1 ≤ C) (hr : 0 < r) (hs : 0 < s)
    (t : (x-z)^2 + (y-w)^2 = (r+s)^2)
    (h : r ≤ C * s) (h' : s ≤ C * r) :
    (graph (gap C)).Adj (locate x y r) (locate z w s) := by
  refine ⟨separate hr hs t.ge, ?_, close_corners hr hs ?_, close_corners hr hs ?_⟩
  · change |level r - level s| ≤ (gap C : ℤ)
    have a := level_le hc1 hr hs h
    have b := level_le hc1 hs hr h'
    rw [abs_le]
    omega
  · linarith [sq_nonneg (y-w)]
  · linarith [sq_nonneg (x-z)]

private theorem root_cell : locate (1/4) (1/4) 1 = (0, 0, 0) := by
  have h : ⌊(1/4 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  simp only [locate, level, cell, Int.log_one_right, side, zpow_zero, div_one, h]

end Dyadic

open PlanarHost.Dyadic in
/-- A single rooted graph for all disk packings of a given adjacent-radius ratio.
The positive similarity centers the root at (1/4, 1/4) and sets its radius to one. -/
theorem addressHost (C : ℝ) (hc : 1 ≤ C) :
    ∃ (H : SimpleGraph Address) (D : ℕ) (o : Address), Bounded H D ∧
      ∀ {V : Type u} (G : SimpleGraph V) (r : V) (x y R : V → ℝ),
        (∀ i, 0 < R i) →
        (∀ i j, i ≠ j → (R i + R j)^2 ≤ (x i - x j)^2 + (y i - y j)^2) →
        (∀ i j, G.Adj i j → (x i - x j)^2 + (y i - y j)^2 = (R i + R j)^2) →
        (∀ i j, G.Adj i j → R i ≤ C * R j) →
        ∃ f : V ↪ Address, f r = o ∧ ∀ i j, G.Adj i j → H.Adj (f i) (f j) := by
  let K := gap C
  refine ⟨graph K, degreeBound K, (0,0,0), graph_bound K, ?_⟩
  intro V G r x y R pos disj tan ratio
  let T (z : V → ℝ) (i : V) := (z i - z r) / R r + 1/4
  let S (i : V) := R i / R r
  let f (i : V) := locate (T x i) (T y i) (S i)
  have sp (i) : 0 < S i := div_pos (pos i) (pos r)
  have simdist (i j : V) :
      (T x i - T x j)^2 + (T y i - T y j)^2 =
        ((x i - x j)^2 + (y i - y j)^2) / (R r)^2 := by
    unfold T
    ring
  have simrad (i j : V) : (S i + S j)^2 = (R i + R j)^2 / (R r)^2 := by
    unfold S
    rw [← add_div, div_pow]
  have simratio (i j : V) (h : G.Adj i j) : S i ≤ C * S j := by
    unfold S
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ratio _ _ h) (pos _).le
  have inj : Function.Injective f := by
    intro i j he
    by_contra ne
    refine separate (sp i) (sp j) ?_ he
    rw [simdist, simrad]
    exact div_le_div_of_nonneg_right (disj _ _ ne) (sq_nonneg _)
  refine ⟨⟨f, inj⟩, ?_, ?_⟩
  · change f r = _
    simpa only [f, T, S, sub_self, zero_div, zero_add, div_self (pos r).ne'] using root_cell
  · intro i j h
    refine adjacent hc (sp i) (sp j) ?_ (simratio i j h) (simratio j i h.symm)
    rw [simdist, simrad, tan i j h]

end PlanarHost

