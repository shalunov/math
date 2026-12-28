import MedianCore
import FiniteChains

/-
One component of a median graph at a fixed scale. The geometric
interface is explicit in Cube below. An oriented side is an element of H.
No representative edge or origin is part of the component data.
-/
namespace MedianCore
noncomputable section
open Finset
open scoped Classical

/-- Standard median graph facts, a finite coloring of the r-th power
and the dimension bound D. The sets of walls are finite only where
the respective fields assert a local finite count. -/
structure Cube (X H : Type*) [PartialOrder H] where
  S : Scheme X
  D : ℕ
  m : ℕ
  rpos : 0 < S.r
  Dpos : 0 < D
  colored : ∀ x, S.color x < m
  inside : X → H → Prop
  up : ∀ {x h k}, inside x h → h ≤ k → inside x k
  opp : H → H
  opposite : ∀ x h, inside x (opp h) ↔ ¬ inside x h
  depth : X → H → ℕ
  pos : ∀ x h, 0 < depth x h ↔ inside x h
  lip : ∀ x y h, depth x h ≤ depth y h + S.d x y
  strict : ∀ {x h k}, inside x h → h < k → depth x h < depth x k
  ball : X → ℕ → Finset X
  mem_ball : ∀ x n y, y ∈ ball x n ↔ S.d x y ≤ n
  sides : X → ℕ → Finset H
  mem_sides : ∀ x n h, h ∈ sides x n ↔ inside x h ∧ depth x h ≤ n
  /-- Separating walls, each oriented by the side containing t. -/
  sep : X → X → X → Finset H
  mem_sep : ∀ t x y h, h ∈ sep t x y ↔ inside t h ∧ ¬(inside x h ↔ inside y h)
  sep_card : ∀ t x y, (sep t x y).card = S.d x y
  /-- Incomparable sides containing x whose complements meet pairwise
  come from pairwise crossing walls. -/
  crossing : ∀ (x : X) (F : Finset H), (∀ h ∈ F, inside x h) →
    (∀ h ∈ F, ∀ k ∈ F, ∃ z, ¬inside z h ∧ ¬inside z k) → Chains.Anti F → F.card ≤ D
  /-- Finite consistent changes of a principal orientation give a vertex.
  This is the finite-hull Helly argument in the proof of Lemma 3. -/
  realize : ∀ (x : X) (F : Finset H), (∀ h ∈ F, inside x h) →
    (∀ h ∈ F, ∀ k, inside x k → k ≤ h → k ∈ F) →
    (∀ h ∈ F, ∀ k ∈ F, ∃ z, ¬inside z h ∧ ¬inside z k) →
    ∃ p, ∀ h, inside x h → (inside p h ↔ h ∉ F)

variable {X H : Type*} [PartialOrder H]

namespace Cube
variable (G : Cube X H)

def L := (4*G.D+1)*G.S.r
def M := G.L + (G.m+3)*G.S.r
def B := 1000 * G.M * G.S.r
def T := 3 * G.B
def R := 10 * (G.D + 1) * G.B
def δ : ℝ := (G.S.r : ℝ) / G.B
def ε : ℝ := 1 / (100 * (G.B : ℝ))
def nd (x : X) (h : H) : ℝ := (G.depth x h : ℝ) / G.B

lemma rM : G.S.r ≤ G.M := by
  unfold M
  rw [Nat.add_mul G.m]
  omega

lemma Mpos : 0 < G.M := G.rpos.trans_le G.rM
lemma MB : G.M ≤ G.B := by
  have hh := Nat.mul_le_mul_left (1000 * G.M) G.rpos
  unfold B
  omega

lemma Bpos : 0 < G.B := G.Mpos.trans_le G.MB
lemma MB' : (0 : ℝ) < G.M := by exact_mod_cast G.Mpos
lemma Bpos' : (0 : ℝ) < G.B := by exact_mod_cast G.Bpos
lemma rpos' : (0 : ℝ) < G.S.r := by exact_mod_cast G.rpos

lemma rR : G.S.r ≤ G.R := by
  refine G.rM.trans (G.MB.trans ?_)
  unfold R
  rw [Nat.mul_assoc, Nat.add_mul]
  omega

lemma reach : G.D * G.T + G.M ≤ G.R := by
  have h := G.MB
  unfold R T
  rw [show G.D * (3 * G.B) = 3 * (G.D * G.B) by ring, Nat.mul_assoc 10, Nat.add_mul]
  omega

lemma δpos : 0 < G.δ := div_pos G.rpos' G.Bpos'

lemma budget : (G.M : ℝ) * G.δ ≤ 1/1000 := by
  have hm := G.MB'
  have hr := G.rpos'
  unfold δ B
  push_cast
  field_simp
  norm_num

lemma small : G.δ ≤ 1/1000 := by
  have hm : (1:ℝ) ≤ G.M := by exact_mod_cast G.Mpos
  exact (le_mul_of_one_le_left G.δpos.le hm).trans G.budget

lemma error : G.ε ≤ G.δ := by
  have hr : (1:ℝ) ≤ G.S.r := by exact_mod_cast G.rpos
  have hb := G.Bpos'
  unfold ε δ
  field_simp
  linarith

lemma scale_error : 10 * (G.T : ℝ) * G.ε = 3/10 := by
  have hb := G.Bpos'
  unfold ε T
  push_cast
  field_simp
  ring

lemma raw_pos {x : X} {h : H} : (0:ℝ) < G.depth x h ↔ G.inside x h := by
  exact_mod_cast G.pos x h

lemma nd_pos {x : X} {h : H} : 0 < G.nd x h ↔ G.inside x h := by
  rw [nd, lt_div_iff₀ G.Bpos', zero_mul]
  exact G.raw_pos

lemma nd_le_three (x : X) (h : H) : G.nd x h ≤ 3 ↔ G.depth x h ≤ G.T := by
  rw [nd, div_le_iff₀ G.Bpos', T]
  exact_mod_cast Iff.rfl

lemma depth_mono (x : X) : Monotone (G.depth x) := by
  intro h k hk
  rcases hk.eq_or_lt with rfl|hlt
  · exact le_rfl
  by_cases hin : G.inside x h
  · exact (G.strict hin hlt).le
  · have := (G.pos x h).not.mpr hin
    omega

lemma nd_mono (x : X) : Monotone (G.nd x) := by
  intro h k hk
  exact div_le_div_of_nonneg_right (by exact_mod_cast G.depth_mono x hk) G.Bpos'.le

lemma raw_close {x y : X} (hxy : G.S.d x y ≤ G.S.r) (h : H) :
    |(G.depth x h : ℝ) - G.depth y h| ≤ G.S.r := by
  have hu : (G.depth x h : ℝ) ≤ (G.depth y h : ℝ) + G.S.r :=
    by exact_mod_cast (G.lip x y h).trans (Nat.add_le_add_left hxy _)
  have hl : (G.depth y h : ℝ) ≤ (G.depth x h : ℝ) + G.S.r := by
    rw [G.S.symm] at hxy
    exact_mod_cast (G.lip y x h).trans (Nat.add_le_add_left hxy _)
  rw [abs_le]
  constructor <;> linarith

lemma nd_close {x y : X} (hxy : G.S.d x y ≤ G.S.r) (h : H) :
    |G.nd x h - G.nd y h| ≤ G.δ := by
  rw [nd, nd, ← sub_div, abs_div, abs_of_pos G.Bpos']
  exact div_le_div_of_nonneg_right (G.raw_close hxy h) G.Bpos'.le


def sideMass (s : Finset X) (w : X → ℝ) (h : H) : ℝ :=
  ∑ z ∈ s, if G.inside z h then w z else 0

/-- Finite probability rows at the chosen scale. No radius bound on
the supports is assumed. For general rows one may first approximate
each row within an arbitrarily small uniform error in ℓ¹. -/
structure Rows where
  support : X → Finset X
  wt : X → X → ℝ
  nonneg : ∀ x z, z ∈ support x → 0 ≤ wt x z
  prob : ∀ x, ∑ z ∈ support x, wt x z = 1
  near : ∀ x y, G.S.d x y ≤ G.R → ∀ h,
    |G.sideMass (support x) (wt x) h - G.sideMass (support y) (wt y) h| ≤ G.ε

namespace Rows
variable {G} (A : G.Rows)

def mass (x : X) := G.sideMass (A.support x) (A.wt x)

lemma close {x y : X} (hxy : G.S.d x y ≤ G.R) (h : H) :
    |A.mass x h - A.mass y h| ≤ G.δ :=
  (A.near _ _ hxy h).trans G.error

lemma mass_mono (x : X) : Monotone (A.mass x) := by
  intro h k hk
  apply sum_le_sum
  intro z hz
  by_cases hh : G.inside z h
  · simp [hh, G.up hh hk]
  · simp only [ite_eq_right hh]
    split
    · exact A.nonneg _ _ hz
    · exact le_refl _

lemma mass_opp (x : X) (h : H) : A.mass x (G.opp h) + A.mass x h = 1 := by
  unfold mass sideMass
  rw [← sum_add_distrib, ← A.prob x]
  apply sum_congr rfl
  intro z _
  by_cases hin : G.inside z h <;> simp [G.opposite, hin]

lemma low_omits {x : X} {h : H} (hlo : A.mass x h < 1) :
    ∃ z ∈ A.support x, ¬ G.inside z h := by
  by_contra! hmem
  have he : A.mass x h = 1 := by
    unfold mass sideMass
    rw [← A.prob x]
    exact sum_congr rfl (fun z hz => ite_eq_left (hmem z hz))
  exact hlo.ne he

lemma joint {x : X} {h k : H} (hh : A.mass x h < 1/2) (hk : A.mass x k < 1/2) :
    ∃ z, ¬ G.inside z h ∧ ¬ G.inside z k := by
  by_contra! he
  have hmass : 1 ≤ A.mass x h + A.mass x k := by
    unfold mass sideMass
    rw [← A.prob x, ← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    by_cases hh : G.inside z h
    · simp only [ite_eq_left hh, le_add_iff_nonneg_right]
      split
      · exact A.nonneg _ _ hz
      · exact le_rfl
    · simp [hh, he z hh]
  linarith

lemma minority_rank (x : X) (F : Finset H)
    (hs : ∀ h ∈ F, G.inside x h ∧ A.mass x h < 1/2)
    (ha : Chains.Anti F) : F.card ≤ G.D :=
  G.crossing x F (fun h hh => (hs h hh).1)
    (fun h hh k hk => A.joint (hs h hh).2 (hs k hk).2) ha

/-- Integrate the pointwise multiplicity of an antichain.
Here no smoothness, doubling, or support-size estimate is used. -/
lemma avg_bound (x : X) (J : Finset H)
    (hc : ∀ z, (J.filter (G.inside z)).card ≤ G.D) :
    ∑ h ∈ J, A.mass x h ≤ (G.D : ℝ) := by
  unfold mass sideMass
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ A.support x, (G.D : ℝ) * A.wt x z := by
      apply sum_le_sum
      intro z hz
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc z) (A.nonneg _ _ hz)
    _ = (G.D : ℝ) := by rw [← mul_sum, A.prob, mul_one]

lemma heavy_width (x : X) (F : Finset H)
    (out : ∀ h ∈ F, ¬ G.inside x h)
    (heavy : ∀ h ∈ F, 1/5 ≤ A.mass x h) :
    Chains.Width F (5*G.D) := by
  intro J hJ ha
  have hc (z : X) : (J.filter (G.inside z)).card ≤ G.D := by
    apply G.crossing z
    · exact fun _ hh => (mem_filter.mp hh).2
    · exact fun _ hh _ hk => ⟨x, out _ (hJ (mem_filter.mp hh).1),
        out _ (hJ (mem_filter.mp hk).1)⟩
    · exact fun _ hh _ hk => ha _ (mem_filter.mp hh).1 _ (mem_filter.mp hk).1
  have hle : (∑ _h ∈ J, (1:ℝ)/5) ≤ G.D :=
    (sum_le_sum (fun h hh => heavy h (hJ hh))).trans (A.avg_bound x J hc)
  rw [sum_const, nsmul_eq_mul] at hle
  have : (J.card : ℝ) ≤ 5 * G.D := by linarith
  exact_mod_cast this


/-- Separate one-dimensional scores into unit-width layers. -/
lemma layer_count (x : X) (F : Finset H) (v : H → ℝ) (n : ℕ)
    (hs : ∀ h ∈ F, G.inside x h ∧ A.mass x h < 1/2)
    (hr : ∀ h ∈ F, 0 ≤ v h ∧ v h < n)
    (gap : ∀ h ∈ F, ∀ k ∈ F, h < k → v k + 1 ≤ v h) :
    F.card ≤ n * G.D := by
  let f (h : H) := ⌊v h⌋₊
  have hmap : Set.MapsTo f F (range n : Finset ℕ) := by
    intro h hh
    exact mem_range.mpr ((Nat.floor_lt (hr h hh).1).mpr (hr h hh).2)
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _i ∈ range n, G.D := by
      apply sum_le_sum
      intro i _
      apply A.minority_rank x
      · exact fun h hh => hs h (mem_filter.mp hh).1
      · intro h hh k hk hlt
        obtain ⟨hhF, hi⟩ := mem_filter.mp hh
        obtain ⟨hkF, ki⟩ := mem_filter.mp hk
        have hsmall : v h < ↑(i+1 : ℕ) :=
          (Nat.floor_lt (hr h hhF).1).mp (hi.trans_lt (Nat.lt_succ_self i))
        have hlarge : (i:ℝ) ≤ v k := by
          rw [← ki]
          exact Nat.floor_le (hr k hkF).1
        push_cast at hsmall
        linarith [gap h hhF k hkF hlt]
    _ = _ := by simp

end Rows
end Cube
end
end MedianCore

