module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-! ## Cut vectors, Euclidean geometry and triangle directions -/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace DLP
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Edge n)
variable {n : ℕ}
def cut (s : Fin n → Bool) : E n :=
  WithLp.toLp 2 (fun e : Edge n => if s e.val.1 = s e.val.2 then (0 : ℝ) else 1)
def poly (n : ℕ) : Set (E n) := convexHull ℝ (Set.range (@cut n))
def half (n : ℕ) : E n := WithLp.toLp 2 (fun _ : Edge n => (1 : ℝ)/2)
def rad : ℝ := 1 / (2 * Real.sqrt 3)
def entry (a : E n) (i j : Fin n) : ℝ :=
  if h : i < j then a ⟨(i,j),h⟩ else if k : j < i then a ⟨(j,i),k⟩ else 0
def Triangle (a : E n) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∃ t u v : ℝ, 0 < t ∧ (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1) ∧
    ∀ x : E n, ⟪a,x⟫ = t * (u * entry x i j + v * entry x i k + u*v * entry x j k)
def Supports (a : E n) (c : ℝ) : Prop :=
  a ≠ 0 ∧ (∀ x ∈ poly n, ⟪a,x⟫ ≤ c) ∧ ∃ x ∈ poly n, ⟪a,x⟫ = c
def face (a : E n) (c : ℝ) : Set (E n) := {x ∈ poly n | ⟪a,x⟫ = c}
def Facet (a : E n) (c : ℝ) : Prop :=
  Supports a c ∧ Submodule.span ℝ {z : E n | ∃ x ∈ face a c, ∃ y ∈ face a c, z = x - y}
    = (ℝ ∙ a)ᗮ
def offset (a : E n) (c : ℝ) : ℝ := (c - ⟪a,half n⟫) / ‖a‖
end DLP
end

/-! ## Quadratic forms on symmetric arrays -/

noncomputable section
open Finset
namespace DLP
variable {n : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
def Good (A : Mat n) : Prop := (∀ i j, A i j = A j i) ∧ ∀ i, A i i = 0
def OnSet (A : Mat n) (S : Finset (Fin n)) : Prop := ∀ i, i ∉ S → ∀ j, A i j = 0
def row (A : Mat n) (i : Fin n) : ℝ := ∑ j, (A i j)^2
def V (A : Mat n) : ℝ := (∑ i, row A i) / 2
def T (A : Mat n) (i j : Fin n) : ℝ := ∑ k, A i k * A j k
def F (A : Mat n) (s : Fin n → ℝ) : ℝ := (∑ i, ∑ j, A i j * s i * s j) / 2
def Sign (u : ℝ) : Prop := u = 1 ∨ u = -1
def Signs (s : Fin n → ℝ) : Prop := ∀ i, Sign (s i)
def Lower (A : Mat n) (t : ℝ) : Prop := ∀ s, Signs s → -t ≤ F A s
def Tri (A : Mat n) (t : ℝ) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ OnSet A {i,j,k} ∧
    ∃ u v : ℝ, Sign u ∧ Sign v ∧ A i j = t*u ∧ A i k = t*v ∧ A j k = t*u*v
end DLP
end

/-! ## The four sign classes and sharpness on three vertices -/

noncomputable section
open Finset
namespace DLP

variable {n : ℕ}

private theorem three_sum {B : Mat n} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hg : Good B) (hs : OnSet B {i,j,k}) :
    (∑ r, ∑ c, B r c) / 2 = B i j + B i k + B j k := by
  have reduce : (∑ r, ∑ c, B r c) =
      ∑ r ∈ ({i,j,k} : Finset (Fin n)), ∑ c ∈ ({i,j,k} : Finset (Fin n)), B r c := by
    refine Eq.trans (sum_subset (subset_univ ({i,j,k} : Finset (Fin n))) ?_).symm ?_
    · intro r _ hr
      exact sum_eq_zero (fun c _ => hs r hr c)
    · refine sum_congr rfl fun r _ => (sum_subset (subset_univ _) ?_).symm
      intro c _ hc
      rw [hg.1 r c, hs c hc r]
  rw [reduce]
  simp only [sum_insert (show i ∉ ({j,k} : Finset (Fin n)) by simp [hij,hik]),
    sum_insert (show j ∉ ({k} : Finset (Fin n)) by simp [hjk]), sum_singleton,
    hg.2, hg.1 j i, hg.1 k i, hg.1 k j]
  ring

private theorem three_V {A : Mat n} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hg : Good A) (hs : OnSet A {i,j,k}) :
    V A = (A i j)^2 + (A i k)^2 + (A j k)^2 := by
  apply three_sum (B := fun r c => (A r c)^2) hij hik hjk
  · constructor
    · intro r c
      dsimp only
      rw [hg.1 r c]
    · intro r
      simp [hg.2]
  · intro r hr c
    simp [hs r hr c]

private theorem three_F {A : Mat n} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hg : Good A) (hs : OnSet A {i,j,k}) (s : Fin n → ℝ) :
    F A s = A i j * s i * s j + A i k * s i * s k + A j k * s j * s k := by
  apply three_sum (B := fun r c => A r c * s r * s c) hij hik hjk
  · constructor
    · intro r c
      dsimp only
      rw [hg.1 r c]
      ring
    · intro r
      simp [hg.2]
  · intro r hr c
    simp [hs r hr c]

private theorem sq_upper {x u : ℝ} (hl : -u ≤ x) (hr : x ≤ u) : x^2 ≤ u^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]

private theorem sq_sign {x u : ℝ} (h : x^2 = u^2) : ∃ p, Sign p ∧ x = u*p := by
  have hz : (x-u)*(x+u) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hz with hp | hp
  · exact ⟨1, Or.inl rfl, by linarith⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩

/-- The four antipodal classes bound each coefficient separately between
`-u` and `u`. At equality, the first two signs force the third. -/
private theorem three_scalar {a b c u : ℝ}
    (h : ∀ p q, Sign p → Sign q → -u ≤ a*p + b*q + c*p*q) :
    (0 ≤ u ∧ a^2 + b^2 + c^2 ≤ 3*u^2) ∧
    (a^2 + b^2 + c^2 = 3*u^2 → ∃ p q, Sign p ∧ Sign q ∧
      a = u*p ∧ b = u*q ∧ c = u*p*q) := by
  have hp : Sign 1 := Or.inl rfl
  have hm : Sign (-1) := Or.inr rfl
  have hpp := h 1 1 hp hp
  have hpm := h 1 (-1) hp hm
  have hmp := h (-1) 1 hm hp
  have hmm := h (-1) (-1) hm hm
  have ha : a^2 ≤ u^2 := sq_upper (by linarith) (by linarith)
  have hb : b^2 ≤ u^2 := sq_upper (by linarith) (by linarith)
  have hc : c^2 ≤ u^2 := sq_upper (by linarith) (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  intro he
  obtain ⟨p,hp',ea⟩ := sq_sign (show a^2 = u^2 by linarith)
  obtain ⟨q,hq',eb⟩ := sq_sign (show b^2 = u^2 by linarith)
  refine ⟨p,q,hp',hq',ea,eb,?_⟩
  rcases hp' with rfl|rfl <;> rcases hq' with rfl|rfl <;> linarith

theorem small_case {n : ℕ} (hn : 3 ≤ n) {A : Mat n} {S : Finset (Fin n)} {u : ℝ}
    (hg : Good A) (hs : OnSet A S) (hc : S.card ≤ 3) (hl : Lower A u) :
    (0 ≤ u ∧ V A ≤ 3*u^2) ∧ (0 < u → V A = 3*u^2 → Tri A u) := by
  obtain ⟨R,sub,_,hr⟩ := exists_subsuperset_card_eq (subset_univ S) hc (by simpa using hn)
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hr
  have hs' : OnSet A {i,j,k} := fun r hr => hs r (fun h => hr (sub h))
  have h : ∀ p q, Sign p → Sign q → -u ≤ A i j*p + A i k*q + A j k*p*q := by
    intro p q hp hq
    let s : Fin n → ℝ := fun r => if r = j then p else if r = k then q else 1
    have hsig : Signs s := by
      intro r
      dsimp [s]
      split
      · exact hp
      · split
        · exact hq
        · exact Or.inl rfl
    have hbound := hl s hsig
    rw [three_F hij hik hjk hg hs'] at hbound
    simpa [s,hij,hik,hjk.symm] using hbound
  rw [three_V hij hik hjk hg hs']
  exact ⟨(three_scalar h).1, fun _ he => ⟨i,j,k,hij,hik,hjk,hs',(three_scalar h).2 he⟩⟩

private theorem sign_prod {a b : ℝ} (ha : Sign a) (hb : Sign b) : Sign (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [Sign]

private theorem sign_sq {a : ℝ} (ha : Sign a) : a^2 = 1 := by
  rcases ha with rfl|rfl <;> norm_num

private theorem sign_triangle {p q : ℝ} (hp : Sign p) (hq : Sign q) :
    -1 ≤ p + q + p*q := by
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> norm_num

theorem tri_case {n : ℕ} {A : Mat n} {t : ℝ} (hg : Good A) (ht : 0 < t)
    (h : Tri A t) : V A = 3*t^2 ∧ Lower A t := by
  obtain ⟨i,j,k,hij,hik,hjk,hs,u,v,hu,hv,ea,eb,ec⟩ := h
  constructor
  · rw [three_V hij hik hjk hg hs,ea,eb,ec]
    simp only [mul_pow,sign_sq hu,sign_sq hv]
    ring
  · intro s hsig
    rw [three_F hij hik hjk hg hs,ea,eb,ec]
    have h' := sign_triangle (sign_prod (sign_prod hu (hsig i)) (hsig j))
      (sign_prod (sign_prod hv (hsig i)) (hsig k))
    have he : u*s i*s j * (v*s i*s k) = u*v*s j*s k := by
      calc
        _ = u*v*s j*s k * (s i)^2 := by ring
        _ = _ := by rw [sign_sq (hsig i),mul_one]
    rw [he] at h'
    linarith only [mul_le_mul_of_nonneg_left h' ht.le]

end DLP
end

/-! ## Contracting two signs and preserving the objective -/

/-! Contraction of two vertices with a prescribed relative sign. -/
noncomputable section
open Finset
namespace DLP

variable {n : ℕ} {A : Mat n} {i j : Fin n}

/-- Keep the ambient vertex type, leaving the removed vertex isolated. -/
def merge (A : Mat n) (i j : Fin n) (e : ℝ) : Mat n := fun k l =>
  if k = i ∨ l = i ∨ k = l then 0
  else if k = j then A j l + e * A i l
  else if l = j then A j k + e * A i k
  else A k l

theorem good_merge (hg : Good A) (i j : Fin n) (e : ℝ) : Good (merge A i j e) := by
  constructor
  · intro k l
    by_cases h : k = l
    · rw [h]
    by_cases hk : k = i
    · simp [merge, hk]
    by_cases hl : l = i
    · simp [merge, hl]
    by_cases hkj : k = j
    · have hlj : l ≠ j := hkj ▸ Ne.symm h
      simp [merge, hl, hkj, hlj, Ne.symm hlj]
    by_cases hlj : l = j
    · simp [merge, hk, hkj, hlj, Ne.symm hkj]
    simp [merge, hk, hl, h, Ne.symm h, hkj, hlj, hg.1 k l]
  · intro k
    simp [merge]

theorem onset_merge {S : Finset (Fin n)} (hg : Good A) (hs : OnSet A S)
    (i : Fin n) (hj : j ∈ S) (e : ℝ) : OnSet (merge A i j e) (S.erase i) := by
  intro k hk l
  by_cases hki : k = i
  · simp [merge, hki]
  have hks : k ∉ S := fun h => hk (mem_erase.mpr ⟨hki,h⟩)
  have hkj : k ≠ j := fun h => hks (h.symm ▸ hj)
  have h0 : ∀ a, A a k = 0 := fun a => (hg.1 a k).trans (hs k hks a)
  simp [merge, hkj, h0, hs k hks]

private def others (i j : Fin n) := (univ.erase i).erase j

private theorem split_sum (h : i ≠ j) (f : Fin n → ℝ) :
    ∑ k, f k = f i + (f j + ∑ k ∈ others i j, f k) := by
  rw [← add_sum_erase univ f (mem_univ i),
    ← add_sum_erase (univ.erase i) f (mem_erase.mpr ⟨h.symm, mem_univ j⟩)]
  rfl

/-- The signed change of any edge sum supported on the two stars. -/
private theorem star_change (h : i ≠ j) (C : Mat n) (hc : Good C)
    (hoff : ∀ k, k ≠ i → k ≠ j → ∀ l, l ≠ i → l ≠ j → C k l = 0)
    (d : Fin n → ℝ) (hd : ∀ k, k ≠ i → k ≠ j → C i k + C j k = d k) :
    (∑ k, ∑ l, C k l) / 2 = C i j + ∑ k ∈ others i j, d k := by
  have hr : (∑ k ∈ others i j, ∑ l, C k l) = ∑ k ∈ others i j, d k := by
    refine sum_congr rfl ?_
    intro k hk
    obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ univ by
      simpa only [others, mem_erase] using hk)
    have h0 : ∑ l ∈ others i j, C k l = 0 := by
      refine sum_eq_zero ?_
      intro l hl
      exact hoff k hki hkj l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1
    rw [split_sum h, h0, add_zero, hc.1 k i, hc.1 k j, hd k hki hkj]
  have hp : (∑ k ∈ others i j, C i k) + (∑ k ∈ others i j, C j k) =
      ∑ k ∈ others i j, d k := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k hk =>
      hd k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  rw [split_sum h, hr, split_sum h (C i), split_sum h (C j), hc.2 i, hc.2 j, hc.1 j i]
  linarith

/-- Squared norm after contracting the pair. -/
theorem V_merge (hg : Good A) (h : i ≠ j) {e : ℝ} (he : Sign e) :
    V (merge A i j e) = V A - (A i j)^2 + 2*e*T A i j := by
  let B := merge A i j e
  have hb := good_merge hg i j e
  let C : Mat n := fun k l => (B k l)^2 - (A k l)^2
  have hc : Good C := by
    constructor
    · intro k l
      dsimp [C, B]
      rw [hg.1 k l, hb.1 k l]
    · intro k
      simp [C, B, hg.2, hb.2]
  have hoff : ∀ k, k ≠ i → k ≠ j → ∀ l, l ≠ i → l ≠ j → C k l = 0 := by
    intro k hki hkj l hli hlj
    by_cases hkl : k = l
    · rw [hkl, hc.2]
    simp [C, B, merge, hki, hkj, hli, hlj, hkl]
  have hp := star_change h C hc hoff (fun k => 2*e*(A i k*A j k)) (by
    intro k hki hkj
    simp only [C, B, merge, h.symm, hki, hkj.symm, ↓reduceIte, or_self, true_or, false_or]
    rcases he with rfl | rfl <;> ring)
  have hij : C i j = -(A i j)^2 := by simp [C, B, merge]
  have ht : T A i j = ∑ k ∈ others i j, A i k * A j k := by
    unfold T
    rw [split_sum h, hg.2 i, hg.2 j]
    ring
  rw [hij, ← mul_sum, ← ht] at hp
  simp only [C, sum_sub_distrib] at hp
  unfold V row
  dsimp [B] at hp
  linarith only [hp]

/-- Recover a signing of the original vertices and isolate the constant term. -/
theorem F_merge (hg : Good A) (h : i ≠ j) (e : ℝ)
    (s : Fin n → ℝ) (hs : Signs s) :
    F A (fun k => if k = i then e*s j else s k) =
    F (merge A i j e) s + e*A i j := by
  let u := fun k => if k = i then e*s j else s k
  let B := merge A i j e
  have hb := good_merge hg i j e
  let C : Mat n := fun k l => A k l * u k * u l - B k l * s k * s l
  have hc : Good C := by
    constructor
    · intro k l
      dsimp [C, B]
      rw [hg.1 k l, hb.1 k l]
      ring
    · intro k
      simp [C, B, hg.2, hb.2]
  have hoff : ∀ k, k ≠ i → k ≠ j → ∀ l, l ≠ i → l ≠ j → C k l = 0 := by
    intro k hki hkj l hli hlj
    by_cases hkl : k = l
    · rw [hkl, hc.2]
    simp [C, u, B, merge, hki, hkj, hli, hlj, hkl]
  have hp := star_change h C hc hoff (fun _ => 0) (by
    intro k hki hkj
    simp [C, B, merge, u, h.symm, hki, hkj.symm]
    ring)
  have hij : C i j = e*A i j := by
    simp only [C, B, merge, u, h.symm, ↓reduceIte, true_or]
    rcases hs j with hx | hx <;> rw [hx] <;> ring
  rw [hij, sum_const_zero, add_zero] at hp
  simp only [C, B, u, sum_sub_distrib] at hp
  unfold F
  linarith only [hp]

theorem merge_bound {n : ℕ} {A : Mat n} {S : Finset (Fin n)} {t : ℝ}
    (hg : Good A) (hs : OnSet A S) (hl : Lower A t)
    (ih : ∀ (B : Mat n) (R : Finset (Fin n)) (u : ℝ), R.card < S.card →
      Good B → OnSet B R → Lower B u → 0 ≤ u ∧ V B ≤ 3*u^2)
    (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (e : ℝ) (he : Sign e) :
    V A - (A i j)^2 + 2*e*T A i j ≤ 3*(t + e*A i j)^2 := by
  rw [← V_merge hg hne he]
  refine (ih (merge A i j e) (S.erase i) _ (card_erase_lt_of_mem hi)
    (good_merge hg i j e) (onset_merge hg hs i hj e) ?_).2
  intro s hsign
  have hp := hl (fun k => if k = i then e*s j else s k) (by
    intro k
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte]
      rcases hsign j with h | h <;> rcases he with rfl | rfl <;> simp [h, Sign]
    · simp only [hki, ↓reduceIte]
      exact hsign k)
  rw [F_merge hg hne e s hsign] at hp
  linarith only [hp]

end DLP
end

/-! ## The strict row inequality by sums of squares -/

noncomputable section
open Finset
namespace DLP
variable {n : ℕ} {A : Mat n} {t : ℝ}

/-- Retaining just the entries at `i` and `j` in the square error
for approximating the j-th row by a multiple of the i-th row. -/
private lemma row_error (hg : Good A) (d t : ℝ) (i j : Fin n) (hne : i ≠ j) :
    (d*A i j)^2 + (3*t*A i j*A i j)^2 ≤
      d^2*row A j - (6*d*t*A i j)*T A i j + (3*t*A i j)^2*row A i := by
  let f (k : Fin n) := (d*A j k - 3*t*A i j*A i k)^2
  calc
    _ = ∑ k ∈ ({i,j} : Finset (Fin n)), f k := by
        simp [f, hne, hg.2, hg.1 j i]
    _ ≤ ∑ k, f k := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => sq_nonneg _)
    _ = _ := by
        unfold row T
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        unfold f
        ring

/-- Per-coordinate diagonal slack in the Cauchy--Schwarz step. -/
private lemma row_slack (hg : Good A) (ht : 0 < t)
    (i j : Fin n) (hne : i ≠ j) (hd : 0 < row A i)
    (hb : 3*t*(A i j)^2 ≤ 2*|A i j|^3 + A i j * T A i j) :
    (2*row A i*|A i j| - 3*t*(A i j)^2)^2 ≤
      (row A i)^2*(row A j + 3*(A i j)^2) - (9*t^2*row A i)*(A i j)^2 := by
  have he := row_error hg (row A i) t i j hne
  have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ 6 * row A i * t by positivity)
  have hab : |A i j|^3 = |A i j| * (A i j)^2 := by
    rw [pow_succ, sq_abs, mul_comm]
  rw [hab] at h
  rw [sub_sq, mul_pow, sq_abs]
  linarith only [he, h]

/-- Equality on every diagonal would force the row to have 3/2 nonzero entries. -/
private lemma row_count (hg : Good A) (ht : 0 < t) (i : Fin n)
    (he : row A i = 3*t^2/2)
    (h : ∀ j ∈ univ.erase i, (2*row A i*|A i j| - 3*t*(A i j)^2)^2 = 0) : False := by
  let s := univ.filter fun j => A i j ≠ 0
  have hj : ∀ j ∈ s, (A i j)^2 = t^2 := by
    intro j hj
    have hn := (mem_filter.mp hj).2
    have hji : j ≠ i := by
      intro hji
      subst j
      exact hn (hg.2 i)
    have heq := sq_eq_zero_iff.mp (h j (mem_erase.mpr ⟨hji, mem_univ _⟩))
    rw [he] at heq
    have hcancel : (3*t*|A i j|)*(t - |A i j|) = 0 := by
      rw [mul_sub, mul_assoc (3*t) |A i j| |A i j|, ← sq, sq_abs]
      linarith only [heq]
    have heq' := (mul_eq_zero.mp hcancel).resolve_left (by have := abs_pos.mpr hn; positivity)
    have ha := sub_eq_zero.mp heq'
    rw [← sq_abs, ← ha]
  have hsum : row A i = (s.card : ℝ)*t^2 := by
    unfold row
    calc
      _ = ∑ j ∈ s, (A i j)^2 := by
        apply (sum_subset (filter_subset _ _) ?_).symm
        intro j hj hnot
        have hz : A i j = 0 := by simpa [s] using hnot
        simp [hz]
      _ = ∑ _j ∈ s, t^2 := sum_congr rfl hj
      _ = _ := by simp
  rw [he] at hsum
  have hcard : ((3:ℕ):ℝ) = ((2*s.card:ℕ):ℝ) := by
    push_cast
    apply mul_right_cancel₀ (show t^2 ≠ 0 by positivity)
    linarith only [hsum]
  have : 3 = 2*s.card := Nat.cast_injective (R := ℝ) hcard
  omega

/-- The merge bounds force each active row to carry strictly more than
half the unordered squared mass. -/
theorem row_strict (hg : Good A) (ht : 0 < t) (hv : V A = 3*t^2)
    (i : Fin n) (hd : 0 < row A i)
    (hb : ∀ j, 3*t*(A i j)^2 ≤ 2*|A i j|^3 + A i j * T A i j) :
    V A / 2 < row A i := by
  by_contra! h
  have hle := sum_le_sum (s := univ.erase i) fun j hj =>
    row_slack hg ht i j (mem_erase.mp hj).1.symm hd (hb j)
  have hr : ∑ j ∈ univ.erase i, row A j = 2*V A - row A i := by
    unfold V
    linarith only [sum_erase_add univ (row A) (mem_univ i)]
  have hx : ∑ j ∈ univ.erase i, (A i j)^2 = row A i := by
    simp [hg.2, row]
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, hr, ← mul_sum, hx, ← mul_sum, hx] at hle
  have hnn := sum_nonneg (s := univ.erase i)
    (fun j _ => sq_nonneg (2*row A i*|A i j| - 3*t*(A i j)^2))
  have hbnd : 0 ≤ (row A i)^2*(2*row A i - V A) := by
    linarith only [hnn, hle, congrArg ((row A i)^2 * ·) hv]
  have he : row A i = V A/2 := by
    have := nonneg_of_mul_nonneg_right hbnd (show 0 < (row A i)^2 by positivity)
    linarith
  apply row_count hg ht i (by linarith only [he, hv])
  apply (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp
  apply le_antisymm _ hnn
  refine hle.trans ?_
  rw [he, hv]
  exact le_of_eq (by ring)

end DLP
end

/-! ## Induction on the support of the rows -/

noncomputable section
open Finset
namespace DLP

variable {n : ℕ}

private theorem combine_merges {x t y : ℝ}
    (h : ∀ e, Sign e → 3*t^2 - x^2 + 2*e*y ≤ 3*(t + e*x)^2) :
    3*t*x^2 ≤ 2*|x|^3 + x*y := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have h' : 3*t*x ≤ 2*x^2 + y := by linarith only [h (-1) (Or.inr rfl)]
    linarith only [mul_le_mul_of_nonneg_left h' hx]
  · rw [abs_of_nonpos hx]
    have h' : y ≤ 3*t*x + 2*x^2 := by linarith only [h 1 (Or.inl rfl)]
    linarith only [mul_le_mul_of_nonpos_left h' hx]

private theorem row_nn (A : Mat n) (i : Fin n) : 0 ≤ row A i :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem many_active {S : Finset (Fin n)} {A : Mat n} {t : ℝ}
    (hc : 4 ≤ S.card) (hg : Good A) (hs : OnSet A S)
    (ha : ∀ i ∈ S, 0 < row A i)
    (ht : 0 < t) (hv : V A = 3*t^2)
    (hm : ∀ i j, i ∈ S → j ∈ S → i ≠ j → ∀ e, Sign e →
      V A - (A i j)^2 + 2*e*T A i j ≤ 3*(t + e*A i j)^2) : False := by
  have hi : ∀ i ∈ S, V A / 2 < row A i := by
    intro i his
    apply row_strict hg ht hv i (ha i his)
    intro j
    by_cases hij : i = j
    · simp [hij, hg.2]
    by_cases hjs : j ∈ S
    · apply combine_merges
      rw [← hv]
      exact hm i j his hjs hij
    · have hz : A i j = 0 := by rw [hg.1 i j, hs j hjs i]
      simp [hz]
  have hsum := (sum_lt_sum_of_nonempty (card_pos.mp (by omega)) hi).trans_le
    (sum_le_univ_sum_of_nonneg (row_nn A))
  rw [sum_const, nsmul_eq_mul] at hsum
  have h4 : (4:ℝ) ≤ S.card := by exact_mod_cast hc
  have hV : 0 ≤ V A / 2 := by rw [hv]; positivity
  have hz := mul_le_mul_of_nonneg_right h4 hV
  unfold V at hsum hz
  linarith only [hsum,hz]

/-- The lower-bound formulation is stable under contraction. No scaling
of the input is needed, and the threshold may initially be any real number. -/
theorem lower_bound (hn : 3 ≤ n) (A : Mat n) (S : Finset (Fin n)) (u : ℝ)
    (hg : Good A) (hs : OnSet A S) (hl : Lower A u) :
    (0 ≤ u ∧ V A ≤ 3*u^2) ∧ (0 < u → V A = 3*u^2 → Tri A u) := by
  suffices aux : ∀ m : ℕ, ∀ (B : Mat n) (R : Finset (Fin n)) (w : ℝ),
      R.card = m → Good B → OnSet B R → Lower B w →
      (0 ≤ w ∧ V B ≤ 3*w^2) ∧ (0 < w → V B = 3*w^2 → Tri B w) from
    aux _ A S u rfl hg hs hl
  clear hg hs hl A S u
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A S u hm hg hs hl
    subst m
    by_cases hc : S.card ≤ 3
    · exact small_case hn hg hs hc hl
    by_cases ha : ∀ i ∈ S, 0 < row A i
    · have hV : 0 < V A := by
        unfold V
        apply half_pos
        exact lt_of_lt_of_le (sum_pos ha (card_pos.mp (by omega)))
          (sum_le_univ_sum_of_nonneg (row_nn A))
      let t := Real.sqrt (V A / 3)
      have ht : 0 < t := Real.sqrt_pos_of_pos (by positivity)
      have hv : V A = 3*t^2 := by
        rw [show t^2 = V A / 3 from Real.sq_sqrt (by positivity)]
        ring
      have hlt : t < u := by
        by_contra! hut
        have hl' : Lower A t := fun s h => le_trans (neg_le_neg hut) (hl s h)
        apply many_active (by omega : 4 ≤ S.card) hg hs ha ht hv
        exact merge_bound hg hs hl' fun B R w hR g s l => (ih _ hR B R w rfl g s l).1
      have hsu : V A < 3*u^2 := by nlinarith only [ht,hlt,hv]
      exact ⟨⟨(ht.trans hlt).le,hsu.le⟩,fun _ h => False.elim (hsu.ne h)⟩
    · push Not at ha
      obtain ⟨i,hi,hz⟩ := ha
      have he := (sum_eq_zero_iff_of_nonneg (s := univ)
        (fun j _ => sq_nonneg (A i j))).mp (le_antisymm hz (row_nn A i))
      refine ih _ (card_erase_lt_of_mem hi) A (S.erase i) u rfl hg ?_ hl
      intro j hj k
      by_cases h : j = i
      · subst j
        exact sq_eq_zero_iff.mp (he k (mem_univ k))
      · exact hs j (fun hj' => hj (mem_erase.mpr ⟨h,hj'⟩)) k

end DLP
end

/-! ## From symmetric arrays to unordered edges -/

noncomputable section
open Finset
open scoped RealInnerProductSpace

namespace DLP
variable {n : ℕ}

/-- The coordinates of a vector indexed by strict pairs, extended symmetrically. -/
theorem entry_good (a : E n) : Good (entry a) := by
  constructor
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [entry, h, not_lt_of_ge h.le]
    · rfl
    · simp [entry, h, not_lt_of_ge h.le]
  · intro i
    simp [entry]

/-- The ordered-pair inner product counts each edge twice. -/
theorem entry_inner (a b : E n) :
    (∑ i, ∑ j, entry a i j * entry b i j) / 2 = ⟪a,b⟫ := by
  let f := fun p : Fin n × Fin n => entry a p.1 p.2 * entry b p.1 p.2
  let g := fun i j : Fin n => if i < j then f (i,j) else 0
  have hg : (∑ i, ∑ j, g i j) = ⟪a,b⟫ := by
    have hs := Finset.sum_subtype (F := inferInstanceAs (Fintype (Edge n))) (p := fun p : Fin n × Fin n => p.1 < p.2)
      (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) (by simp) f
    rw [sum_filter, Fintype.sum_prod_type] at hs
    refine hs.trans ?_
    rw [PiLp.inner_apply]
    apply sum_congr rfl
    rintro ⟨⟨i,j⟩,h⟩ _
    change i < j at h
    simp [f, entry, h, RCLike.inner_apply, mul_comm]
  have hsplit (i j : Fin n) : entry a i j * entry b i j = g i j + g j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [g, f, h, not_lt_of_ge h.le]
    · simp [g, f, entry]
    · simp [g, f, h, not_lt_of_ge h.le, (entry_good a).1 i j, (entry_good b).1 i j]
  have hg' : (∑ i, ∑ j, g j i) = ⟪a,b⟫ := by rw [sum_comm]; exact hg
  simp_rw [hsplit, sum_add_distrib]
  rw [hg, hg']
  ring

private def probe (i j : Fin n) : E n :=
  if h : i < j then EuclideanSpace.single ⟨(i,j),h⟩ 1
  else if k : j < i then EuclideanSpace.single ⟨(j,i),k⟩ 1 else 0

private theorem inner_probe (a : E n) (i j : Fin n) : ⟪a,probe i j⟫ = entry a i j := by
  unfold probe entry
  split_ifs <;> simp [EuclideanSpace.inner_single_right]

private theorem probe_entry {i j : Fin n} (hne : i ≠ j) (x y : Fin n) :
    entry (probe i j) x y =
      if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then 1 else 0 := by
  unfold probe entry
  split_ifs <;> simp [EuclideanSpace.single, PiLp.single_apply, Subtype.ext_iff] <;> omega

/-- The four signed triangle inequalities, up to positive scale, are precisely
the equal-magnitude, positive-product triangles of the symmetric array. -/
theorem entry_triangle (a : E n) : Triangle a ↔ ∃ t : ℝ, 0 < t ∧ Tri (entry a) t := by
  constructor
  · rintro ⟨i,j,k,hij,hik,hjk,t,u,v,ht,hu,hv,h⟩
    refine ⟨t,ht,i,j,k,hij,hik,hjk,?_,u,v,hu,hv,?_,?_,?_⟩
    · intro x hx y
      simp only [mem_insert, mem_singleton, not_or] at hx
      by_cases he : x = y
      · subst y
        exact (entry_good a).2 x
      · simpa [inner_probe, probe_entry he, Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2]
          using h (probe x y)
    · simpa [inner_probe, probe_entry hij, hij.symm, hik.symm, hjk.symm] using h (probe i j)
    · simpa [inner_probe, probe_entry hik, hij, hij.symm, hik.symm, hjk] using h (probe i k)
    · simpa [inner_probe, probe_entry hjk, hij, hik, mul_assoc] using h (probe j k)
  · rintro ⟨t,ht,i,j,k,hij,hik,hjk,hs,u,v,hu,hv,hij',hik',hjk'⟩
    refine ⟨i,j,k,hij,hik,hjk,t,u,v,ht,hu,hv,?_⟩
    intro b
    let S : Finset (Fin n) := {i,j,k}
    have expand : ⟪a,b⟫ = (∑ r ∈ S, ∑ c ∈ S, entry a r c * entry b r c) / 2 := by
      rw [← entry_inner]
      congr 1
      refine Eq.trans (sum_subset (subset_univ S) ?_).symm ?_
      · intro r _ hr
        exact sum_eq_zero fun c _ => by rw [hs r hr c, zero_mul]
      · refine sum_congr rfl fun r _ => (sum_subset (subset_univ S) ?_).symm
        intro c _ hc
        rw [(entry_good a).1 r c, hs c hc r, zero_mul]
    rw [expand]
    have ha := entry_good a
    have hb := entry_good b
    simp only [S, sum_insert (show i ∉ ({j,k} : Finset (Fin n)) by simp [hij,hik]),
      sum_insert (show j ∉ ({k} : Finset (Fin n)) by simp [hjk]), sum_singleton,
      ha.2, ha.1 j i, ha.1 k i, ha.1 k j, hb.2, hb.1 j i, hb.1 k i, hb.1 k j,
      hij', hik', hjk']
    ring

end DLP
end

/-! ## The signed weighted maximum -/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace DLP
variable {n : ℕ}

theorem mass (a : E n) : V (entry a) = ‖a‖^2 := by
  unfold V row
  simp only [sq]
  rw [entry_inner, real_inner_self_eq_norm_mul_norm]

theorem coord_inner (a x : E n) : ⟪a,x⟫ = ∑ e, a e * x e := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  simp [RCLike.inner_apply, mul_comm]

theorem half_inner (a : E n) : ⟪a,half n⟫ = (∑ e, a e) / 2 := by
  rw [coord_inner, Finset.sum_div]
  exact sum_congr rfl fun i _ => by change a i * (1 / 2) = a i / 2; ring

theorem norm_edges (a : E n) : ‖a‖ = Real.sqrt (∑ e, (a e)^2) := by
  rw [norm_eq_sqrt_real_inner, coord_inner]
  simp only [sq]

def spin (s : Fin n → Bool) (i : Fin n) : ℝ := if s i then 1 else -1

private theorem spin_signs (s : Fin n → Bool) : Signs (spin s) := by
  intro i
  unfold spin Sign
  cases s i <;> simp

private theorem spin_surj {x : Fin n → ℝ} (hx : Signs x) :
    ∃ s : Fin n → Bool, spin s = x := by
  refine ⟨fun i => decide (x i = 1), ?_⟩
  funext i
  rcases hx i with h|h <;> norm_num [spin,h]

private theorem edge_spin (a : E n) (s : Fin n → Bool) (i j : Fin n) :
    entry a i j * spin s i * spin s j =
      -2 * (entry a i j * entry (cut s - half n) i j) := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · simp only [entry, hij, ↓reduceDIte, PiLp.sub_apply, cut, half, spin]
    cases s i <;> cases s j <;> norm_num <;> ring
  · simp [entry]
  · simp only [entry, not_lt_of_ge hji.le, hji, ↓reduceDIte, PiLp.sub_apply,
      cut, half, spin]
    cases s i <;> cases s j <;> norm_num <;> ring

theorem cut_identity (a : E n) (s : Fin n → Bool) :
    F (entry a) (spin s) = -2 * (⟪a,cut s⟫ - ⟪a,half n⟫) := by
  rw [← inner_sub_right, ← entry_inner, F]
  simp_rw [edge_spin, ← mul_sum]
  ring

private theorem threshold_eq (a : E n) :
    3 * (2 * (rad * ‖a‖))^2 = V (entry a) := by
  have h : 0 < Real.sqrt 3 := by positivity
  rw [mass, rad]
  field_simp
  nlinarith only [congrArg (fun t : ℝ => t * ‖a‖^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

theorem optimal_cut (hn : 3 ≤ n) (a : E n) :
    ∃ s : Fin n → Bool, (∀ t, ⟪a,cut t⟫ ≤ ⟪a,cut s⟫) ∧
      ⟪a,half n⟫ + rad * ‖a‖ ≤ ⟪a,cut s⟫ ∧
      (⟪a,cut s⟫ = ⟪a,half n⟫ + rad * ‖a‖ ↔ a = 0 ∨ Triangle a) := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun s => ⟪a,cut s⟫) univ_nonempty
  have hmax : ∀ t, ⟪a,cut t⟫ ≤ ⟪a,cut s⟫ := fun t => hs t (mem_univ t)
  let u := 2 * (⟪a,cut s⟫ - ⟪a,half n⟫)
  let v := 2 * (rad * ‖a‖)
  have hl : Lower (entry a) u := by
    intro x hx
    obtain ⟨t,rfl⟩ := spin_surj hx
    rw [cut_identity]
    dsimp [u]
    linarith only [hmax t]
  obtain ⟨⟨hu,hb⟩,he⟩ := lower_bound hn (entry a) univ u (entry_good a)
    (fun i hi => False.elim (hi (mem_univ i))) hl
  have hv : 3*v^2 = V (entry a) := threshold_eq a
  have hv0 : 0 ≤ v := by unfold v rad; positivity
  have hvu : v ≤ u := by nlinarith only [hu,hb,hv]
  have hbound : ⟪a,half n⟫ + rad * ‖a‖ ≤ ⟪a,cut s⟫ := by
    unfold v u at hvu
    linarith only [hvu]
  refine ⟨s, hmax, hbound, ?_⟩
  constructor
  · intro heq
    by_cases hz : a = 0
    · exact Or.inl hz
    right
    have huv : u = v := by unfold u v; rw [heq]; ring
    have hp : 0 < u := by rw [huv]; unfold v rad; positivity
    exact (entry_triangle a).mpr ⟨u, hp, he hp (by rw [huv,hv])⟩
  · rintro (rfl|htri)
    · simp
    obtain ⟨t,ht,ht'⟩ := (entry_triangle a).mp htri
    obtain ⟨hm,hlo⟩ := tri_case (entry_good a) ht ht'
    have htv : t = v := by nlinarith only [hv0,ht,hm,hv]
    have hl' := hlo _ (spin_signs s)
    rw [cut_identity, htv] at hl'
    unfold v at hl'
    linarith only [hbound,hl']

theorem weight_certificate (hn : 3 ≤ n) (a : E n) :
    ∃ s : Fin n → Bool,
      (∀ t, (∑ e, a e * cut t e) ≤ ∑ e, a e * cut s e) ∧
      (∑ e, a e) / 2 + rad * Real.sqrt (∑ e, (a e)^2) ≤ ∑ e, a e * cut s e ∧
      ((∑ e, a e * cut s e) = (∑ e, a e) / 2 + rad * Real.sqrt (∑ e, (a e)^2) ↔
        a = 0 ∨ Triangle a) := by
  have h := optimal_cut hn a
  simp only [half_inner] at h
  simpa only [coord_inner, norm_edges] using h

end DLP
end

/-! ## The constraints on the center from each triple -/

noncomputable section
open scoped RealInnerProductSpace
namespace DLP
variable {n : ℕ}

/-- Test the proposed ball in a three-coordinate normal direction. -/
private lemma ball_three_bound {z : E n} {r : ℝ} (hr : 0 ≤ r)
    (hb : Metric.closedBall z r ⊆ poly n)
    (e f g : Edge n) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (a b c L : ℝ) (h3 : a*a + b*b + c*c = 3)
    (hc : ∀ s, a * cut s e + b * cut s f + c * cut s g ≤ L) :
    a * z e + b * z f + c * z g + r * Real.sqrt 3 ≤ L := by
  let d : E n := EuclideanSpace.single e a + EuclideanSpace.single f b +
    EuclideanSpace.single g c
  have hdot (x : E n) : ⟪d,x⟫ = a * x e + b * x f + c * x g := by
    simp only [d, inner_add_left, EuclideanSpace.inner_single_left, conj_trivial]
  have hd : ⟪d,d⟫ = 3 := by
    rw [hdot]
    simpa [d, EuclideanSpace.single, PiLp.single_apply, hef, heg, hfg,
      hef.symm, heg.symm, hfg.symm] using h3
  have hp : poly n ⊆ {x : E n | ⟪d,x⟫ ≤ L} := by
    apply convexHull_min
    · rintro _ ⟨s, rfl⟩
      change ⟪d,cut s⟫ ≤ L
      rw [hdot]
      exact hc s
    · intro x hx y hy u v hu hv huv
      change ⟪d,x⟫ ≤ L at hx
      change ⟪d,y⟫ ≤ L at hy
      change ⟪d, u • x + v • y⟫ ≤ L
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc
        _ ≤ u * L + v * L := add_le_add (mul_le_mul_of_nonneg_left hx hu)
          (mul_le_mul_of_nonneg_left hy hv)
        _ = L := by rw [← add_mul, huv, one_mul]
  have hpos : 0 < Real.sqrt 3 := by positivity
  have hnorm : ‖d‖ = Real.sqrt 3 := by rw [norm_eq_sqrt_real_inner, hd]
  have hmem : z + (r / Real.sqrt 3) • d ∈ Metric.closedBall z r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hpos.le), hnorm,
      div_mul_cancel₀ _ hpos.ne']
  have h : ⟪d, z + (r / Real.sqrt 3) • d⟫ ≤ L := hp (hb hmem)
  rw [inner_add_right, real_inner_smul_right, hd, hdot] at h
  have ht : r / Real.sqrt 3 * 3 = r * Real.sqrt 3 := by
    calc
      _ = r / Real.sqrt 3 * (Real.sqrt 3 * Real.sqrt 3) := by
        rw [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']
  rwa [ht] at h

private lemma edge_of_ne {i k : Fin n} (h : i ≠ k) :
    ∃ e : Edge n, (e.val = (i,k) ∨ e.val = (k,i)) ∧
      ∀ s : Fin n → Bool, cut s e = if s i = s k then 0 else 1 := by
  rcases h.lt_or_gt with h|h
  · exact ⟨⟨(i,k),h⟩, Or.inl rfl, fun _ => rfl⟩
  · refine ⟨⟨(k,i),h⟩, Or.inr rfl, ?_⟩
    intro s
    change (if s k = s i then (0 : ℝ) else 1) = _
    exact if_congr eq_comm rfl rfl

/-- Each coordinate lies on a triple. Its four signed inequalities give
both a radius bound and equality of that coordinate to one half. -/
private lemma center_edge (hn : 3 ≤ n) {z : E n} {r : ℝ}
    (hr : rad ≤ r) (hb : Metric.closedBall z r ⊆ poly n)
    (e : Edge n) : r = rad ∧ z e = 1/2 := by
  obtain ⟨⟨i,j⟩, hij⟩ := e
  change i < j at hij
  let e : Edge n := ⟨(i,j), hij⟩
  have hk : ∃ k : Fin n, i ≠ k ∧ j ≠ k := by
    have hij' : i.val < j.val := hij
    have aux (m : ℕ) (hm : m < n) (hi : i.val ≠ m) (hj : j.val ≠ m) :
        ∃ k : Fin n, i ≠ k ∧ j ≠ k :=
      ⟨⟨m,hm⟩, fun h => hi (congrArg Fin.val h), fun h => hj (congrArg Fin.val h)⟩
    by_cases h0 : i.val = 0
    · by_cases h1 : j.val = 1
      · exact aux 2 (by omega) (by omega) (by omega)
      · exact aux 1 (by omega) (by omega) h1
    · exact aux 0 (by omega) h0 (by omega)
  obtain ⟨k, hik, hjk⟩ := hk
  obtain ⟨f, hf, hf'⟩ := edge_of_ne hik
  obtain ⟨g, hg, hg'⟩ := edge_of_ne hjk
  have hef : e ≠ f := by
    intro he
    have h := congrArg Subtype.val he
    rcases hf with h'|h' <;> simp [e,h',hjk,hik] at h
  have heg : e ≠ g := by
    intro he
    have h := congrArg Subtype.val he
    rcases hg with h'|h' <;> simp [e,h',hjk,hik,hij.ne] at h
  have hfg : f ≠ g := by
    intro he
    have h := congrArg Subtype.val he
    rcases hf with h'|h' <;> rcases hg with h''|h'' <;>
      simp [h',h'',hij.ne,hik,hjk.symm] at h
  have he' (s : Fin n → Bool) : cut s e = if s i = s j then 0 else 1 := rfl
  have hc (s : Fin n → Bool) :
      (1 * cut s e + 1 * cut s f + 1 * cut s g ≤ 2) ∧
      (1 * cut s e + (-1) * cut s f + (-1) * cut s g ≤ 0) ∧
      ((-1) * cut s e + 1 * cut s f + (-1) * cut s g ≤ 0) ∧
      ((-1) * cut s e + (-1) * cut s f + 1 * cut s g ≤ 0) := by
    rw [he', hf', hg']
    cases s i <;> cases s j <;> cases s k <;> norm_num
  have hr0 : 0 ≤ r := le_trans (by unfold rad; positivity) hr
  have h := ball_three_bound hr0 hb e f g hef heg hfg
  have h1 := h 1 1 1 2 (by norm_num) (fun s => (hc s).1)
  have h2 := h 1 (-1) (-1) 0 (by norm_num) (fun s => (hc s).2.1)
  have h3 := h (-1) 1 (-1) 0 (by norm_num) (fun s => (hc s).2.2.1)
  have h4 := h (-1) (-1) 1 0 (by norm_num) (fun s => (hc s).2.2.2)
  have hpos : 0 < 2 * Real.sqrt 3 := by positivity
  have hlo := (div_le_iff₀ hpos).mp hr
  change r = rad ∧ z e = 1/2
  constructor
  · apply le_antisymm _ hr
    apply (le_div_iff₀ hpos).mpr
    linarith only [h1,h2,h3,h4]
  · linarith only [hlo,h1,h2,h3,h4]

theorem center_unique {n : ℕ} (hn : 3 ≤ n) {z : E n} {r : ℝ} (hr : rad ≤ r)
    (hb : Metric.closedBall z r ⊆ poly n) : r = rad ∧ z = half n := by
  let e : Edge n := ⟨(⟨0,by omega⟩,⟨1,by omega⟩), by
    exact Nat.zero_lt_one⟩
  refine ⟨(center_edge hn hr hb e).1, ?_⟩
  ext f
  exact (center_edge hn hr hb f).2

end DLP
end

/-! ## Facets from finite perturbations at the point of contact -/

/-! A supporting hyperplane tangent to a positive-radius inscribed ball cuts out
a facet. The finite set of cuts permits a small tilt about the face. At a point
of the sphere the supporting direction is unique up to scaling. -/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace DLP
variable {n : ℕ}

private theorem radius_pos : 0 < rad := by
  unfold rad
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))

private def contact (w : E n) : E n := half n + (rad / ‖w‖) • w

private theorem contact_mem {w : E n} (hw : w ≠ 0) :
    contact w ∈ Metric.closedBall (half n) rad := by
  have hn := norm_pos_iff.mpr hw
  rw [Metric.mem_closedBall, dist_eq_norm, contact, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_pos radius_pos hn).le, div_mul_cancel₀ _ hn.ne']

private theorem contact_eq {w : E n} (hw : w ≠ 0) :
    ⟪w,contact w⟫ = ⟪w,half n⟫ + rad * ‖w‖ := by
  rw [contact, inner_add_right, real_inner_smul_self_right, ← mul_assoc,
    div_mul_cancel₀ _ (norm_pos_iff.mpr hw).ne']

private theorem contact_normal {a w : E n} (ha : a ≠ 0)
    (hb : Metric.closedBall (half n) rad ⊆ poly n)
    (h : ∀ x ∈ poly n, ⟪w,x⟫ ≤ ⟪w,contact a⟫) : w ∈ ℝ ∙ a := by
  by_cases hw : w = 0
  · exact hw.symm ▸ (ℝ ∙ a).zero_mem
  have hn := norm_pos_iff.mpr ha
  have hle := h _ (hb (contact_mem hw))
  rw [contact_eq hw, contact, inner_add_right, real_inner_smul_right, add_le_add_iff_left,
    div_mul_eq_mul_div, le_div_iff₀ hn, mul_assoc, mul_comm ‖w‖, real_inner_comm] at hle
  have he : ⟪a,w⟫ = ‖a‖ * ‖w‖ :=
    le_antisymm (real_inner_le_norm a w) (le_of_mul_le_mul_left hle radius_pos)
  exact Submodule.mem_span_singleton.mpr ⟨_, (inner_eq_norm_mul_iff_div (𝕜 := ℝ) ha).mp he⟩

/-- A direction constant on the exposed face can be added with a sufficiently
small positive coefficient while preserving support at every point of that face. -/
private theorem tilt {a b p : E n} {c : ℝ} (hs : Supports a c) (hp : p ∈ face a c)
    (hb : ∀ x ∈ face a c, ⟪b,x⟫ = ⟪b,p⟫) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ poly n, ⟪a + t • b,x⟫ ≤ ⟪a + t • b,p⟫ := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ s : Fin n → Bool,
      ⟪a + t • b,cut s⟫ ≤ ⟪a + t • b,p⟫ := by
    apply eventually_all.mpr
    intro s
    have hk : cut s ∈ poly n := subset_convexHull ℝ _ ⟨s,rfl⟩
    rcases (hs.2.1 _ hk).lt_or_eq with hlt | heq
    · have hc (x : E n) : ContinuousAt (fun t : ℝ => ⟪a,x⟫ + t * ⟪b,x⟫) 0 :=
        continuousAt_const.add (continuousAt_id.mul continuousAt_const)
      have hstrict := (hc (cut s)).eventually_lt (hc p) (by simpa [hp.2] using hlt)
      exact hstrict.mono fun t ht => by
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact ht.le
    · exact Eventually.of_forall fun t => by
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          heq, hp.2, hb _ ⟨hk,heq⟩]
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, h⟩ := (hpos.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t, ht, ?_⟩
  change poly n ⊆ {x | ⟪a + t • b,x⟫ ≤ ⟪a + t • b,p⟫}
  refine convexHull_min ?_ (convex_halfSpace_le (innerSL ℝ (a + t • b)).toLinearMap.isLinear _)
  rintro _ ⟨s,rfl⟩
  exact h s

/-- Every supporting plane at the inradius has face direction equal to its
entire codimension-one parallel subspace. -/
theorem contact_facet {a : E n} {c : ℝ} (hb : Metric.closedBall (half n) rad ⊆ poly n)
    (hs : Supports a c) (he : offset a c = rad) : Facet a c := by
  let U := Submodule.span ℝ {z : E n | ∃ x ∈ face a c, ∃ y ∈ face a c, z = x - y}
  refine ⟨hs, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right, hx.2, hy.2, sub_self]
  have hp : contact a ∈ face a c := by
    refine ⟨hb (contact_mem hs.1), ?_⟩
    rw [contact_eq hs.1, ← (div_eq_iff (norm_pos_iff.mpr hs.1).ne').mp he, add_sub_cancel]
  have hU : Uᗮ ≤ ℝ ∙ a := by
    intro b hb'
    have hconst : ∀ x ∈ face a c, ⟪b,x⟫ = ⟪b,contact a⟫ := by
      intro x hx
      have hdiff : x - contact a ∈ U := Submodule.subset_span ⟨x,hx,contact a,hp,rfl⟩
      exact sub_eq_zero.mp (by rw [← inner_sub_right]; exact (U.mem_orthogonal' b).mp hb' _ hdiff)
    obtain ⟨t,ht,htilt⟩ := tilt hs hp hconst
    have htmem := contact_normal hs.1 hb htilt
    apply ((ℝ ∙ a).smul_mem_iff ht.ne').mp
    simpa only [add_sub_cancel_left] using
      (ℝ ∙ a).sub_mem htmem (Submodule.mem_span_singleton_self a)
  simpa only [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le hU
end DLP
end

/-! ## Containment, support, distance and the four triangle facets -/

noncomputable section
open scoped RealInnerProductSpace
namespace DLP
variable {n : ℕ}

theorem cut_mem (s : Fin n → Bool) : cut s ∈ poly n :=
  subset_convexHull ℝ _ ⟨s,rfl⟩

/-- Project a putative missing point onto the compact convex hull. The
displacement separates that point from every cut, violating the cut bound. -/
theorem inball (hn : 3 ≤ n) : Metric.closedBall (half n) rad ⊆ poly n := by
  intro x hx
  have hc : Convex ℝ (poly n) := convex_convexHull ℝ _
  have hne : (poly n).Nonempty := ⟨_,cut_mem (fun _ => false)⟩
  have hk : IsCompact (poly n) := (Set.finite_range (@cut n)).isCompact_convexHull ℝ
  obtain ⟨y,hy,hm⟩ := exists_norm_eq_iInf_of_complete_convex hne hk.isComplete hc x
  have hsep := (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hm
  obtain ⟨s,_,hb,_⟩ := optimal_cut hn (x-y)
  have hs := hsep _ (cut_mem s)
  rw [inner_sub_right] at hs
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hle := (real_inner_le_norm (x-y) (x-half n)).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg (x-y)))
  rw [inner_sub_right] at hle
  have hzero : ‖x-y‖^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    rw [← real_inner_self_eq_norm_sq, inner_sub_right]
    linarith only [hs,hb,hle]
  have he := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  exact he.symm ▸ hy

theorem cut_hull_bound {a : E n} {c : ℝ} (h : ∀ s, ⟪a,cut s⟫ ≤ c) :
    ∀ x ∈ poly n, ⟪a,x⟫ ≤ c := by
  change poly n ⊆ {x | ⟪a,x⟫ ≤ c}
  refine convexHull_min ?_ (convex_halfSpace_le (innerSL ℝ a).toLinearMap.isLinear _)
  rintro _ ⟨s,rfl⟩
  exact h s

/-- Distance and all equality cases, including supports of any dimension. -/
theorem all_supports (hn : 3 ≤ n) (a : E n) (c : ℝ) (h : Supports a c) :
    rad ≤ offset a c ∧ (offset a c = rad ↔ Triangle a) := by
  obtain ⟨s,hm,hb,he⟩ := optimal_cut hn a
  have hs : ⟪a,cut s⟫ = c := by
    obtain ⟨y,hy,hyc⟩ := h.2.2
    exact le_antisymm (h.2.1 _ (cut_mem s)) (hyc ▸ cut_hull_bound hm y hy)
  rw [hs] at hb he
  have ha := norm_pos_iff.mpr h.1
  rw [offset, le_div_iff₀ ha, div_eq_iff ha.ne']
  refine ⟨by linarith only [hb], ?_⟩
  rw [or_iff_right h.1] at he
  exact Iff.trans ⟨by intro h'; linarith only [h'], by intro h'; linarith only [h']⟩ he

theorem triangle_face (hn : 3 ≤ n) (a : E n) (h : Triangle a) :
    Facet a (⟪a,half n⟫ + rad * ‖a‖) ∧ offset a (⟪a,half n⟫ + rad * ‖a‖) = rad := by
  obtain ⟨t,ht,htri⟩ := (entry_triangle a).mp h
  have hnz : a ≠ 0 := by
    have hv := (tri_case (entry_good a) ht htri).1
    rw [mass] at hv
    intro ha
    rw [ha,norm_zero] at hv
    nlinarith only [ht,hv]
  obtain ⟨s,hm,_,he⟩ := optimal_cut hn a
  have hs := he.mpr (Or.inr h)
  have hsup : Supports a (⟪a,half n⟫ + rad * ‖a‖) :=
    ⟨hnz, cut_hull_bound (fun w => (hm w).trans_eq hs), cut s, cut_mem s, hs⟩
  have hd := (all_supports hn _ _ hsup).2.mpr h
  exact ⟨contact_facet (inball hn) hsup hd, hd⟩

theorem metric_supports (hn : 3 ≤ n) (a : E n) (c : ℝ) (hs : Supports a c) :
    Metric.infDist (half n) {x : E n | ⟪a,x⟫ = c} = offset a c ∧
    rad ≤ Metric.infDist (half n) (face a c) ∧
    (Metric.infDist (half n) (face a c) = rad ↔ Triangle a) := by
  obtain ⟨hmin,heq⟩ := all_supports hn a c hs
  have hp := norm_pos_iff.mpr hs.1
  have hd : 0 ≤ offset a c := le_trans (by unfold rad; positivity) hmin
  let y := half n + (offset a c / ‖a‖) • a
  have hy : ⟪a,y⟫ = c := by
    unfold y
    rw [inner_add_right, real_inner_smul_self_right, ← mul_assoc,
      div_mul_cancel₀ _ hp.ne', offset, div_mul_cancel₀ _ hp.ne', add_sub_cancel]
  have hdist : dist (half n) y = offset a c := by
    rw [dist_comm, dist_eq_norm]
    unfold y
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hd hp.le),
      div_mul_cancel₀ _ hp.ne']
  have hlow : ∀ x, ⟪a,x⟫ = c → offset a c ≤ dist (half n) x := by
    intro x hx
    rw [offset,div_le_iff₀ hp,dist_comm,dist_eq_norm,mul_comm]
    have h := real_inner_le_norm a (x - half n)
    rwa [inner_sub_right,hx] at h
  have hf : (face a c).Nonempty := by
    obtain ⟨x,hx,hxc⟩ := hs.2.2
    exact ⟨x,hx,hxc⟩
  have hdf : offset a c ≤ Metric.infDist (half n) (face a c) :=
    (Metric.le_infDist hf).mpr (fun {x} hx => hlow x hx.2)
  refine ⟨?_,hmin.trans hdf,?_⟩
  · apply le_antisymm
    · rw [← hdist]
      exact Metric.infDist_le_dist_of_mem hy
    · exact (Metric.le_infDist ⟨y,hy⟩).mpr (fun {x} hx => hlow x hx)
  · constructor
    · intro h
      exact heq.mp (le_antisymm (hdf.trans_eq h) hmin)
    intro ht
    have hyb : y ∈ Metric.closedBall (half n) rad := by
      rw [Metric.mem_closedBall, dist_comm, hdist, heq.mpr ht]
    have hyf : y ∈ face a c := ⟨inball hn hyb,hy⟩
    exact le_antisymm ((Metric.infDist_le_dist_of_mem hyf).trans_eq
      (hdist.trans (heq.mpr ht))) (hmin.trans hdf)

theorem explicit_triangle {n : ℕ} (hn : 3 ≤ n) (i j k : Fin n) (hij : i < j) (hjk : j < k)
    (u v : ℝ) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    ∃ a : E n, (∀ x : E n, ⟪a,x⟫ = u * entry x i j + v * entry x i k + u*v * entry x j k) ∧
      Facet a ((1 + u + v + u*v) / 2) ∧ offset a ((1 + u + v + u*v) / 2) = rad := by
  have hik := hij.trans hjk
  let e : Edge n := ⟨(i,j),hij⟩
  let f : Edge n := ⟨(i,k),hik⟩
  let g : Edge n := ⟨(j,k),hjk⟩
  have hef : e ≠ f := by simp [e,f,hjk.ne]
  have heg : e ≠ g := by simp [e,g,hij.ne]
  have hfg : f ≠ g := by simp [f,g,hij.ne]
  let a : E n := EuclideanSpace.single e u + EuclideanSpace.single f v +
    EuclideanSpace.single g (u*v)
  have hdot (x : E n) : ⟪a,x⟫ = u * x e + v * x f + u*v * x g := by
    simp only [a, inner_add_left, EuclideanSpace.inner_single_left, conj_trivial]
  have he (x : E n) : ⟪a,x⟫ = u*entry x i j + v*entry x i k + u*v*entry x j k := by
    rw [hdot]
    simp only [entry,hij,hjk,hik,↓reduceDIte,e,f,g]
  have htri : Triangle a :=
    ⟨i,j,k,hij.ne,hik.ne,hjk.ne,1,u,v,one_pos,hu,hv,fun x => by rw [one_mul,he]⟩
  have hnorm : ‖a‖ = Real.sqrt 3 := by
    rw [norm_eq_sqrt_real_inner, hdot]
    have hs : u*u + v*v + u*v*(u*v) = 3 := by
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num
    simp [a, EuclideanSpace.single, hef, heg, hfg,
      hef.symm, heg.symm, hfg.symm, hs]
  have hconst : ⟪a,half n⟫ + rad * ‖a‖ = (1 + u + v + u*v) / 2 := by
    rw [hdot, hnorm, rad]
    change u*(1/2) + v*(1/2) + u*v*(1/2) + 1/(2*Real.sqrt 3)*Real.sqrt 3 = _
    have hpos : 0 < Real.sqrt 3 := by positivity
    field_simp
    ring
  refine ⟨a,he,?_⟩
  rw [← hconst]
  exact triangle_face hn a htri

end DLP
end

/-! ## Main theorems -/

open scoped RealInnerProductSpace
open Finset
namespace DLP

theorem signed_weight_cut :
  ∀ {n : ℕ}, 3 ≤ n → ∀ a : E n, ∃ s : Fin n → Bool,
    (∀ t, (∑ e, a e * cut t e) ≤ ∑ e, a e * cut s e) ∧
    (∑ e, a e) / 2 + rad * Real.sqrt (∑ e, (a e)^2) ≤ ∑ e, a e * cut s e ∧
    ((∑ e, a e * cut s e) = (∑ e, a e) / 2 + rad * Real.sqrt (∑ e, (a e)^2) ↔
      a = 0 ∨ Triangle a) := by
  intro n hn a
  exact weight_certificate hn a

theorem inradius :
  ∀ {n : ℕ}, 3 ≤ n →
    Metric.closedBall (half n) rad ⊆ poly n ∧
    IsGreatest {r : ℝ | ∃ z : E n, Metric.closedBall z r ⊆ poly n} rad ∧
    ∀ (z : E n) (r : ℝ), rad ≤ r → Metric.closedBall z r ⊆ poly n →
      r = rad ∧ z = half n := by
  intro n hn
  refine ⟨inball hn, ⟨⟨half n, inball hn⟩, ?_⟩, fun _ _ => center_unique hn⟩
  rintro r ⟨z,hz⟩
  rcases le_total r rad with h|h
  · exact h
  · exact (center_unique hn h hz).1.le

theorem support_distance :
  ∀ {n : ℕ}, 3 ≤ n → ∀ (a : E n) (c : ℝ), Supports a c →
    rad ≤ offset a c ∧ (offset a c = rad ↔ Triangle a) ∧
    (offset a c = rad → Facet a c) := by
  intro n hn a c hs
  exact ⟨(all_supports hn a c hs).1, (all_supports hn a c hs).2,
    contact_facet (inball hn) hs⟩

theorem touching_facets :
  ∀ {n : ℕ}, 3 ≤ n → ∀ (a : E n) (c : ℝ),
    (Facet a c ∧ offset a c = rad) ↔
    (Triangle a ∧ c = ⟪a,half n⟫ + rad * ‖a‖) := by
  intro n hn a c
  constructor
  · rintro ⟨h,hc⟩
    refine ⟨(all_supports hn a c h.1).2.mp hc, ?_⟩
    have he := (div_eq_iff (norm_pos_iff.mpr h.1.1).ne').mp hc
    linarith only [he]
  · rintro ⟨h,rfl⟩
    exact triangle_face hn a h

theorem triangle_inequalities :
  ∀ {n : ℕ}, 3 ≤ n → ∀ i j k : Fin n, i < j → j < k →
    ∀ u v : ℝ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) →
    ∃ a : E n, (∀ x : E n, ⟪a,x⟫ = u * entry x i j + v * entry x i k + u*v * entry x j k) ∧
      Facet a ((1 + u + v + u*v) / 2) ∧ offset a ((1 + u + v + u*v) / 2) = rad := by
  intro n hn i j k hij hjk u v hu hv
  exact explicit_triangle hn i j k hij hjk u v hu hv

theorem metric_facets :
  ∀ {n : ℕ}, 3 ≤ n → ∀ (a : E n) (c : ℝ), Supports a c →
    Metric.infDist (half n) {x : E n | ⟪a,x⟫ = c} = offset a c ∧
    rad ≤ Metric.infDist (half n) (face a c) ∧
    (Metric.infDist (half n) (face a c) = rad ↔ Triangle a) := by
  intro n hn a c hs
  exact metric_supports hn a c hs

end DLP
