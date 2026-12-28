import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-
Private companion to the proof for finite-dimensional median graphings.
Lean 4.35.0, mathlib v4.35.0.

All finite wall counts are local. No global enumeration is part of the data.
This file treats the geometric and combinatorial estimates, with their
hypotheses displayed in the statements. The standard Borel arguments,
the median-graph facts and the union theorem are in the written proof.
-/
namespace MedianCore

noncomputable section
open Finset
open scoped Classical

def clip (t : ℝ) : ℝ := min (max t 0) 1

lemma clip_mem (t : ℝ) : 0 ≤ clip t ∧ clip t ≤ 1 := by
  exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

lemma clip_mono : Monotone clip := by
  intro a b hab
  exact min_le_min (max_le_max hab le_rfl) le_rfl

lemma clip_low {t : ℝ} (ht : t ≤ 0) : clip t = 0 := by
  simp [clip, max_eq_right ht]

lemma clip_high {t : ℝ} (ht : 1 ≤ t) : clip t = 1 :=
  min_eq_right (ht.trans (le_max_left _ _))

lemma clip_dist (a b : ℝ) : |clip a - clip b| ≤ |a-b| := by
  have aux (u v : ℝ) : |min u 1 - min v 1| ≤ |u-v| := by
    rw [abs_sub_le_iff]
    have ha := le_abs_self (u-v)
    have hb := neg_le_abs (u-v)
    rcases le_total u 1 with hu|hu <;> rcases le_total v 1 with hv|hv
    · rw [min_eq_left hu, min_eq_left hv]
      constructor <;> linarith
    · rw [min_eq_left hu, min_eq_right hv]
      constructor <;> linarith
    · rw [min_eq_right hu, min_eq_left hv]
      constructor <;> linarith
    · rw [min_eq_right hu, min_eq_right hv]
      constructor <;> linarith
  exact (aux _ _).trans (abs_max_sub_max_le_abs _ _ _)

def weight (s q : ℝ) := clip (2-s) * clip (7 - 20*q)

lemma weight_mem (s q : ℝ) : 0 ≤ weight s q ∧ weight s q ≤ 1 := by
  have A := clip_mem (2-s)
  have B := clip_mem (7-20*q)
  exact ⟨mul_nonneg A.1 B.1, (mul_le_mul A.2 B.2 B.1 zero_le_one).trans (by simp)⟩

lemma weight_ne {s q : ℝ} (h : weight s q ≠ 0) : s < 2 ∧ q < 7/20 := by
  constructor
  · by_contra! hn
    exact h (by simp [weight, clip_low (show 2-s ≤ 0 by linarith)])
  · by_contra! hn
    exact h (by simp [weight, clip_low (show 7-20*q ≤ 0 by linarith)])

lemma weight_big {s q : ℝ} (hs : s ≤ 3/2) (hq : q ≤ 3/10) :
    1/2 ≤ weight s q := by
  unfold weight
  rw [clip_high (show 1 ≤ 7 - 20*q by linarith), mul_one]
  exact le_min ((show (1:ℝ)/2 ≤ 2-s by linarith).trans (le_max_left _ _)) (by norm_num)

lemma weight_dist {s t q v δ : ℝ} (hs : |s-t| ≤ δ) (hq : |q-v| ≤ δ) :
    |weight s q - weight t v| ≤ 21*δ := by
  have ds := clip_dist (2-s) (2-t)
  rw [show 2-s-(2-t) = -(s-t) by ring, abs_neg] at ds
  have dq := clip_dist (7-20*q) (7-20*v)
  rw [show 7-20*q-(7-20*v) = -(20*(q-v)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 20)] at dq
  have A := clip_mem (7-20*q)
  have B := clip_mem (2-t)
  refine (abs_sub_le _ (clip (2-t) * clip (7-20*q)) _).trans ?_
  unfold weight
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg A.1, abs_of_nonneg B.1]
  have l := mul_le_mul_of_nonneg_left A.2 (abs_nonneg (clip (2-s) - clip (2-t)))
  have r := mul_le_mul_of_nonneg_right B.2 (abs_nonneg (clip (7-20*q) - clip (7-20*v)))
  linarith

section Local

variable {X H : Type*} [PartialOrder H]

/-- Input on a single finite window. Depth is divided by the scale B. -/
structure Window (X H : Type*) [PartialOrder H] where
  walls : Finset H
  observers : Finset X
  candidates : Finset X
  inside : X → H → Prop
  base : X
  pivot : X
  depth : X → H → ℝ
  mass : X → H → ℝ
  M : ℕ
  D : ℕ
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1/1000
  budget : (M : ℝ) * δ ≤ 1/1000
  upward : ∀ {u h k}, inside u h → h ≤ k → inside u k
  mono : Monotone (depth base)
  depthClose : ∀ y ∈ observers, ∀ h, |depth y h - depth base h| ≤ δ
  massClose : ∀ y ∈ observers, ∀ h, |mass y h - mass base h| ≤ δ
  candClose : ∀ u ∈ candidates, ∀ h, |mass u h - mass base h| ≤ δ
  /-- Exactly the forced exits of the majority shift used here. -/
  exit : ∀ h, 0 < depth base h → depth base h ≤ 3 → mass base h ≤ 2/5 → ¬ inside pivot h
  /-- The walls separating the pivot from a window vertex. -/
  count : ∀ u ∈ candidates,
    (walls.filter (fun k => inside u k ∧ ¬ inside pivot k)).card ≤ M
  /-- Any antichain of these minor sides consists of pairwise crossing walls. -/
  rank : ∀ F : Finset H, (∀ h ∈ F, 0 < depth base h ∧ mass base h < 3/10) →
    (∀ h ∈ F, ∀ k ∈ F, h < k → False) → F.card ≤ D

namespace Window
variable (W : Window X H)

def upper (h : H) : Finset H := W.walls.filter (fun k => h ≤ k)
def w (y : X) (h : H) := weight (W.depth y h) (W.mass y h)
def total (y : X) (h : H) := ∑ k ∈ W.upper h, W.w y k

/-- Here 125δ = 1/(8M) when δ = r/B and B = 1000Mr.
Outside a side the score can be negative. The test at 1 is unchanged. -/
def score (y : X) (h : H) := W.depth y h - (125 * W.δ) * W.total y h

def low (u : X) (h : H) : Prop := W.inside u h ∧ W.mass u h < 1/4

def changes (h : H) : Prop :=
  (∃ u ∈ W.candidates, W.low u h) ∧
  (∃ y ∈ W.observers, 1 ≤ W.score y h) ∧
  (∃ z ∈ W.observers, W.score z h < 1)

def unstable : Finset H := W.walls.filter W.changes

lemma nonneg (y : X) (h : H) : 0 ≤ W.w y h := (weight_mem _ _).1

lemma score_le (y : X) (h : H) : W.score y h ≤ W.depth y h :=
  sub_le_self _ (mul_nonneg (by have := W.pos; positivity)
    (sum_nonneg fun k _ => W.nonneg y k))

lemma depth_mass {h : H} (hc : W.changes h) :
    0 < W.depth W.base h ∧ W.mass W.base h < 3/10 := by
  obtain ⟨⟨u, hu, _, hq⟩, ⟨y, hy, hb⟩, _⟩ := hc
  have hd := W.depthClose y hy h
  have hm := W.candClose u hu h
  rw [abs_le] at hd hm
  constructor <;> linarith [W.small, W.score_le y h]


def strip (h : H) : Finset H :=
  (W.upper h).filter (fun k => 0 < W.depth W.base k ∧
    W.depth W.base k ≤ 3 ∧ W.mass W.base k ≤ 2/5)

/-- The same finite set works for the union of the supports, even if the
majority preference varies along the carrier. -/
lemma strip_card {h : H} (hc : W.changes h) : (W.strip h).card ≤ W.M := by
  obtain ⟨u, hu, hlow⟩ := hc.1
  refine le_trans (card_le_card ?_) (W.count u hu)
  intro k hk
  obtain ⟨hup, hd, hb, hq⟩ := mem_filter.mp hk
  obtain ⟨hw, hle⟩ := mem_filter.mp hup
  exact mem_filter.mpr ⟨hw, W.upward hlow.1 hle, W.exit k hd hb hq⟩

lemma restrict_sum {h : H} (hc : W.changes h) {y : X}
    (ds : ∀ k, |W.depth y k - W.depth W.base k| ≤ W.δ)
    (dq : ∀ k, |W.mass y k - W.mass W.base k| ≤ W.δ) :
    W.total y h = ∑ k ∈ W.strip h, W.w y k := by
  refine (sum_subset (filter_subset _ (W.upper h)) ?_).symm
  intro k hk hn
  by_contra hw
  have he := weight_ne hw
  have hd := abs_le.mp (ds k)
  have hq := abs_le.mp (dq k)
  apply hn
  exact mem_filter.mpr ⟨hk, (W.depth_mass hc).1.trans_le (W.mono (mem_filter.mp hk).2),
    by linarith [W.small], by linarith [W.small]⟩

lemma base_sum {h : H} (hc : W.changes h) :
    W.total W.base h = ∑ k ∈ W.strip h, W.w W.base k :=
  W.restrict_sum hc (by intro k; simpa using W.pos.le) (by intro k; simpa using W.pos.le)

lemma sum_bound {h : H} (hc : W.changes h) : W.total W.base h ≤ (W.M : ℝ) := by
  rw [W.base_sum hc]
  have hc' : ((W.strip h).card : ℝ) ≤ (W.M : ℝ) := by exact_mod_cast W.strip_card hc
  calc
    _ ≤ ∑ _k ∈ W.strip h, (1 : ℝ) := sum_le_sum (fun k _ => (weight_mem _ _).2)
    _ = ((W.strip h).card : ℝ) := by simp
    _ ≤ _ := hc'

lemma sum_close {h : H} (hc : W.changes h) {y : X} (hy : y ∈ W.observers) :
    |W.total y h - W.total W.base h| ≤ 21/1000 := by
  rw [W.base_sum hc, W.restrict_sum hc (W.depthClose y hy) (W.massClose y hy), ← sum_sub_distrib]
  have hc' : ((W.strip h).card : ℝ) ≤ (W.M : ℝ) := by exact_mod_cast W.strip_card hc
  calc
    _ ≤ ∑ k ∈ W.strip h, |W.w y k - W.w W.base k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ W.strip h, 21*W.δ :=
      sum_le_sum (fun k _ => weight_dist (W.depthClose y hy k) (W.massClose y hy k))
    _ = ((W.strip h).card : ℝ) * (21*W.δ) := by simp
    _ ≤ (W.M : ℝ) * (21*W.δ) :=
      mul_le_mul_of_nonneg_right hc' (by have := W.pos; positivity)
    _ ≤ _ := by linarith [W.budget]

lemma score_close {h : H} (hc : W.changes h) {y : X} (hy : y ∈ W.observers) :
    |W.score y h - W.score W.base h| ≤ 4*W.δ := by
  have hd := abs_le.mp (W.depthClose y hy h)
  have hs := abs_le.mp (W.sum_close hc hy)
  have ha := mul_le_mul_of_nonneg_left hs.1 W.pos.le
  have hb := mul_le_mul_of_nonneg_left hs.2 W.pos.le
  unfold score
  rw [abs_le]
  constructor <;> linarith [W.pos]

lemma near_one {h : H} (hc : W.changes h) :
    1 - 4*W.δ ≤ W.score W.base h ∧ W.score W.base h ≤ 1 + 4*W.δ := by
  obtain ⟨y, hy, hp⟩ := hc.2.1
  obtain ⟨z, hz, hn⟩ := hc.2.2
  constructor
  · linarith [abs_le.mp (W.score_close hc hy)]
  · linarith [abs_le.mp (W.score_close hc hz)]

lemma changes_heavy {h : H} (hc : W.changes h) : 1/2 ≤ W.w W.base h := by
  have hb := (W.near_one hc).2
  unfold score at hb
  refine weight_big ?_ (W.depth_mass hc).2.le
  have hmul := mul_le_mul_of_nonneg_left (W.sum_bound hc) W.pos.le
  linarith [W.budget, W.small]

lemma score_gap {h k : H} (hh : h ∈ W.walls) (hlt : h < k) :
    W.score W.base h + (125 * W.δ) * W.w W.base h ≤ W.score W.base k := by
  have sub : W.upper k ⊆ (W.upper h).erase h := by
    intro t ht
    obtain ⟨htw, hkt⟩ := mem_filter.mp ht
    have hht := hlt.trans_le hkt
    exact mem_erase.mpr ⟨hht.ne', mem_filter.mpr ⟨htw, hht.le⟩⟩
  have hself : h ∈ W.upper h := mem_filter.mpr ⟨hh, le_refl _⟩
  have hsum : W.total W.base k + W.w W.base h ≤ W.total W.base h := by
    unfold total
    rw [← sum_erase_add _ _ hself]
    exact add_le_add_left
      (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => W.nonneg _ t)) _
  have hmul := mul_le_mul_of_nonneg_left hsum W.pos.le
  unfold score
  linarith [W.mono hlt.le]

theorem no_nested {h k : H} (hh : h ∈ W.unstable) (hk : k ∈ W.unstable)
    (hlt : h < k) : False := by
  obtain ⟨hhw, hc⟩ := mem_filter.mp hh
  have kc := (mem_filter.mp hk).2
  have hmul := mul_le_mul_of_nonneg_left (W.changes_heavy hc) W.pos.le
  linarith [(W.near_one hc).1, (W.near_one kc).2, W.score_gap hhw hlt, W.pos]

theorem unstable_card : W.unstable.card ≤ W.D := by
  apply W.rank
  · exact fun _ hh => W.depth_mass (mem_filter.mp hh).2
  · exact fun _ hh _ hk => W.no_nested hh hk


/-- The first mass test uses u, not y. -/
def admit (y u : X) : Prop := ∀ h ∈ W.walls, W.low u h → 1 ≤ W.score y h
def bits (y : X) := W.unstable.filter (fun h => 1 ≤ W.score y h)
def view (y : X) := W.candidates.filter (W.admit y)

lemma admit_of_bits {y z : X} (hy : y ∈ W.observers) (hz : z ∈ W.observers)
    (he : W.bits y = W.bits z) {u : X} (hu : u ∈ W.candidates)
    (ha : W.admit y u) : W.admit z u := by
  intro h hh hl
  have hgood := ha h hh hl
  by_contra! hbad
  have hc : W.changes h := ⟨⟨u, hu, hl⟩, ⟨y, hy, hgood⟩, ⟨z, hz, hbad⟩⟩
  have hmem : h ∈ W.bits y := mem_filter.mpr ⟨mem_filter.mpr ⟨hh, hc⟩, hgood⟩
  rw [he] at hmem
  exact hbad.not_ge (mem_filter.mp hmem).2

lemma view_of_bits {y z : X} (hy : y ∈ W.observers) (hz : z ∈ W.observers)
    (he : W.bits y = W.bits z) : W.view y = W.view z := by
  ext u
  simp only [view, mem_filter]
  exact ⟨fun h => ⟨h.1, W.admit_of_bits hy hz he h.1 h.2⟩,
         fun h => ⟨h.1, W.admit_of_bits hz hy he.symm h.1 h.2⟩⟩

def decode (b : Finset H) : Finset X :=
  if h : ∃ y ∈ W.observers, W.bits y = b then W.view h.choose else ∅

theorem view_count : (W.observers.image W.view).card ≤ 2^W.D := by
  have surj : Set.SurjOn W.decode W.unstable.powerset (W.observers.image W.view) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    refine ⟨W.bits y, mem_powerset.mpr (filter_subset _ _), ?_⟩
    have hep : ∃ z ∈ W.observers, W.bits z = W.bits y := ⟨y, hy, rfl⟩
    rw [decode, dite_eq_left hep]
    exact W.view_of_bits hep.choose_spec.1 hy hep.choose_spec.2
  have hc := card_le_card_of_surjOn W.decode surj
  rw [card_powerset] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) W.unstable_card)

end Window

end Local


section Greedy

variable {X : Type*}

/-- A single ambient distance and color order. The distance is the graph
distance in one component, even when the admissible set is disconnected. -/
structure Scheme (X : Type*) where
  d : X → X → ℕ
  symm : ∀ x y, d x y = d y x
  diag : ∀ x, d x x = 0
  tri : ∀ x y z, d x z ≤ d x y + d y z
  r : ℕ
  color : X → ℕ
  proper : ∀ x y, color x = color y → d x y ≤ r → x = y

namespace Scheme
variable (S : Scheme X)

def net (S : Scheme X) (P : X → Prop) : ℕ → X → Prop
  | 0 => fun _ => False
  | n+1 => fun u => S.net P n u ∨
    P u ∧ S.color u = n ∧ ∀ v, S.net P n v → S.r < S.d u v

lemma previous {P : X → Prop} {n : ℕ} {u : X} (h : S.net P n u) :
    S.net P (n+1) u := by
  rw [net]
  exact Or.inl h

lemma subset {P : X → Prop} {n : ℕ} {u : X} (h : S.net P n u) : P u := by
  induction n with
  | zero => simp [net] at h
  | succ n ih =>
    rw [net] at h
    exact h.elim ih (fun hn => hn.1)

theorem separated {P : X → Prop} {n : ℕ} {u v : X} (hu : S.net P n u)
    (hv : S.net P n v) (hd : S.d u v ≤ S.r) : u = v := by
  induction n with
  | zero => simp [net] at hu
  | succ n ih =>
    rw [net] at hu hv
    rcases hu with hu|⟨_, hcu, hu⟩ <;> rcases hv with hv|⟨_, hcv, hv⟩
    · exact ih hu hv
    · exact False.elim ((hv u hu).not_ge ((S.symm v u).trans_le hd))
    · exact False.elim ((hu v hv).not_ge hd)
    · exact S.proper u v (hcu.trans hcv.symm) hd

theorem covers {P : X → Prop} {n : ℕ} {u : X} (hu : P u) (hn : S.color u < n) :
    ∃ v, S.net P n v ∧ S.d u v ≤ S.r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : S.color u < n
    · obtain ⟨v, hv, hd⟩ := ih h
      exact ⟨v, S.previous hv, hd⟩
    by_cases hnear : ∃ v, S.net P n v ∧ S.d u v ≤ S.r
    · obtain ⟨v, hv, hd⟩ := hnear
      exact ⟨v, S.previous hv, hd⟩
    refine ⟨u, ?_, by rw [S.diag]; omega⟩
    rw [net]
    exact Or.inr ⟨hu, by omega, fun v hv => lt_of_not_ge
      (fun hd => hnear ⟨v, hv, hd⟩)⟩

theorem local_net {P Q : X → Prop} (n : ℕ) (u : X)
    (h : ∀ v, S.d u v ≤ n * S.r → (P v ↔ Q v)) :
    S.net P n u ↔ S.net Q n u := by
  induction n generalizing u with
  | zero => simp [net]
  | succ n ih =>
    simp only [net]
    rw [ih u (fun v hv => h v (by rw [Nat.succ_mul]; omega)),
      h u (by rw [S.diag]; omega)]
    refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    apply forall_congr'
    intro v
    by_cases hv : S.d u v ≤ S.r
    · rw [ih v (fun w hw => h w (by rw [Nat.succ_mul]; have := S.tri u v w; omega))]
    · simp [lt_of_not_ge hv]


variable {H : Type*} [PartialOrder H]

/-- Equality of local views forces distinct anchors more than r apart.
The predicates may be different arbitrarily far outside the window. -/
lemma same_view {W : Window X H} {P : X → X → Prop} {a : X → X} {m : ℕ}
    (fit : ∀ y ∈ W.observers, ∀ u ∈ W.candidates, P y u ↔ W.admit y u)
    (reach : ∀ y ∈ W.observers, ∀ u, S.d (a y) u ≤ m * S.r → u ∈ W.candidates)
    (anchor : ∀ y ∈ W.observers, S.net (P y) m (a y))
    {y z : X} (hy : y ∈ W.observers) (hz : z ∈ W.observers)
    (he : W.view y = W.view z) (hd : S.d (a y) (a z) ≤ S.r) :
    a y = a z := by
  have hlocal : ∀ u, S.d (a y) u ≤ m * S.r → (P y u ↔ P z u) := by
    intro u hu
    have hw := reach y hy u hu
    rw [fit y hy u hw, fit z hz u hw]
    have hmem : u ∈ W.view y ↔ u ∈ W.view z := by rw [he]
    simpa [Window.view, hw] using hmem
  exact S.separated ((S.local_net _ _ hlocal).mp (anchor y hy)) (anchor z hz) hd

end Scheme
end Greedy

section Packing


variable {X Y Z : Type*}

lemma bound_by_code (s : Finset X) (a : X → Y) (fallback : Y) (code : X → Z)
    (t : Finset Z) (hin : ∀ y ∈ s, code y ∈ t)
    (same : ∀ y ∈ s, ∀ z ∈ s, code y = code z → a y = a z) :
    (s.image a).card ≤ t.card := by
  let f (b : Z) := if h : ∃ y ∈ s, code y = b then a h.choose else fallback
  refine card_le_card_of_surjOn f ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  refine ⟨code y, hin y hy, ?_⟩
  have hep : ∃ z ∈ s, code z = code y := ⟨y, hy, rfl⟩
  dsimp only [f]
  rw [dite_eq_left hep]
  exact same _ hep.choose_spec.1 _ hy hep.choose_spec.2

/-- Within one integer bin, the scaled coordinates differ by less than r. -/
lemma bin_close {r m n : ℕ} (hr : 0 < r) (he : m / r = n / r) :
    Nat.dist m n ≤ r := by
  have hm := Nat.div_add_mod m r
  have hn := Nat.div_add_mod n r
  rw [he] at hm
  unfold Nat.dist
  have h1 := Nat.mod_lt m hr
  have h2 := Nat.mod_lt n hr
  omega

lemma bins_close {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {u v : Fin N → ℕ} (he : ∀ i, N * u i / r = N * v i / r) :
    (∑ i, Nat.dist (u i) (v i)) ≤ r := by
  apply Nat.le_of_mul_le_mul_left _ hN
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin N, r := by
      apply sum_le_sum
      intro i _
      rw [← Nat.dist_mul_left]
      exact bin_close hr (he i)
    _ = _ := by simp


variable {H : Type*} [PartialOrder H]

/-- An integer-grid packing estimate. The written proof also supplies a
smaller constant by a volume argument in the same coordinates. -/
theorem anchor_bound (W : Window X H) (S : Scheme X) {P : X → X → Prop}
    {a : X → X} {m C N : ℕ} (hN : 0 < N) (hr : 0 < S.r)
    (fit : ∀ y ∈ W.observers, ∀ u ∈ W.candidates, P y u ↔ W.admit y u)
    (reach : ∀ y ∈ W.observers, ∀ u, S.d (a y) u ≤ m * S.r → u ∈ W.candidates)
    (anchor : ∀ y ∈ W.observers, S.net (P y) m (a y))
    (c : X → Fin N → ℕ)
    (box : ∀ y ∈ W.observers, ∀ i, Nat.dist (c (a y) i) (c W.pivot i) ≤ C*S.r)
    (dist : ∀ y ∈ W.observers, ∀ z ∈ W.observers,
      S.d (a y) (a z) ≤ ∑ i, Nat.dist (c (a y) i) (c (a z) i)) :
    (W.observers.image a).card ≤ 2^W.D * (N * (2*C) + 1)^N := by
  let u (y : X) (i : Fin N) := c (a y) i + C*S.r - c W.pivot i
  let code (y : X) := (W.view y, fun i : Fin N => N * u y i / S.r)
  let t := (W.observers.image W.view) ×ˢ
    Fintype.piFinset (fun _i : Fin N => range (N * (2*C) + 1))
  have hb (y : X) (hy : y ∈ W.observers) (i : Fin N) : u y i ≤ 2*C*S.r := by
    have hh := box y hy i
    unfold Nat.dist at hh
    dsimp [u]
    rw [Nat.mul_assoc]
    omega
  have hIn (y : X) (hy : y ∈ W.observers) : code y ∈ t := by
    refine mem_product.mpr ⟨mem_image_of_mem _ hy, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.div_le_of_le_mul (calc
      N * u y i ≤ N * (2*C*S.r) := Nat.mul_le_mul_left _ (hb y hy i)
      _ = S.r * (N * (2*C)) := by ring)
  have hSame (y : X) (hy : y ∈ W.observers) (z : X) (hz : z ∈ W.observers)
      (he : code y = code z) : a y = a z := by
    apply S.same_view fit reach anchor hy hz (congrArg Prod.fst he)
    refine (dist y hy z hz).trans ?_
    have hh := bins_close hN hr (u := u y) (v := u z)
      (fun i => congrFun (congrArg Prod.snd he) i)
    refine le_trans (sum_le_sum ?_) hh
    intro i _
    have by' := box y hy i
    have bz' := box z hz i
    dsimp [u]
    unfold Nat.dist at *
    omega
  refine (bound_by_code W.observers a W.pivot code t hIn hSame).trans ?_
  dsimp [t]
  rw [card_product, Fintype.card_piFinset_const, card_range]
  exact Nat.mul_le_mul_right _ W.view_count

end Packing


end
end MedianCore
