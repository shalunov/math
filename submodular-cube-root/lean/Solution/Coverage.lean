import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp


/-! ## Basic -/
noncomputable section
open Finset
namespace Cube
variable {V : Type} [DecidableEq V]

structure Target (f : Finset V → ℝ) : Prop where
  empty : f ∅ = 0
  mono : ∀ {A B}, A ⊆ B → f A ≤ f B
  submod : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

def gain (f : Finset V → ℝ) (T A : Finset V) := f (T ∪ A) - f T

variable {f : Finset V → ℝ}
lemma Target.nn (hf : Target f) (A) : 0 ≤ f A := hf.empty ▸ hf.mono (empty_subset A)

lemma Target.gain_nn (hf : Target f) (T A) : 0 ≤ gain f T A :=
  sub_nonneg.mpr (hf.mono subset_union_left)

lemma Target.gain_mono (hf : Target f) (T) {A B} (h : A ⊆ B) :
    gain f T A ≤ gain f T B :=
  sub_le_sub (hf.mono (union_subset_union Subset.rfl h)) le_rfl

lemma Target.drop (hf : Target f) (T B C : Finset V) :
    gain f T (B ∩ C) ≤ gain f T B - gain f (T ∪ C) B := by
  have h := hf.submod (T ∪ B) (T ∪ C)
  rw [show (T ∪ B) ∪ (T ∪ C) = T ∪ C ∪ B by ext; simp; tauto,
      show (T ∪ B) ∩ (T ∪ C) = T ∪ (B ∩ C) by ext; simp; tauto] at h
  unfold gain
  linarith

lemma Target.diminish (hf : Target f) {T U : Finset V} (h : T ⊆ U) (B) :
    gain f U B ≤ gain f T B := by
  have d := hf.drop T B U
  rw [union_eq_right.mpr h] at d
  linarith [hf.gain_nn T (B ∩ U)]

lemma Target.gain_le (hf : Target f) (T A) : gain f T A ≤ f A := by
  simpa [gain, hf.empty] using hf.diminish (empty_subset T) A

/-- Greedy base supported in A, with every partial sum bounded by the residual. -/
theorem Target.greedy (hf : Target f) (T A : Finset V) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, i ∉ A → y i = 0) ∧
      (∀ B : Finset V, ∑ i ∈ B, y i ≤ gain f T B) ∧ ∑ i ∈ A, y i = gain f T A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simpa using hf.gain_nn T, by simp [gain]⟩
  | @insert i A hi ih =>
    obtain ⟨y, hy, hs, hb, ha⟩ := ih
    let v := gain f (T ∪ A) {i}
    let z := fun j => y j + if i = j then v else 0
    have sumz (B : Finset V) : ∑ j ∈ B, z j = ∑ j ∈ B, y j + if i ∈ B then v else 0 := by
      simp [z, sum_add_distrib]
    refine ⟨z, fun j => add_nonneg (hy j) (by split; exact hf.gain_nn _ _; exact le_rfl), ?_, ?_, ?_⟩
    · intro j hj
      simp only [mem_insert, not_or] at hj
      simp [z, hs j hj.2, Ne.symm hj.1]
    · intro B
      rw [sumz]
      split
      · rename_i h
        have e : ∑ j ∈ B, y j = ∑ j ∈ B ∩ A, y j := by
          symm
          apply sum_subset inter_subset_left
          intro j hj hn
          exact hs j (fun hj' => hn (mem_inter.mpr ⟨hj,hj'⟩))
        rw [e]
        have d := hf.diminish (union_subset_union (Subset.rfl : T ⊆ T) (inter_subset_right (s₁ := B) (s₂ := A))) {i}
        have u := hf.mono (show T ∪ (B ∩ A) ∪ {i} ⊆ T ∪ B from
          union_subset (union_subset_union Subset.rfl inter_subset_left)
            (singleton_subset_iff.mpr (mem_union_right _ h)))
        have b := hb (B ∩ A)
        dsimp [v, gain] at *
        linarith
      · simpa using hb B
    · rw [sumz, sum_insert hi, hs i hi, ha, ite_eq_left (mem_insert_self ..)]
      unfold v gain
      rw [show T ∪ A ∪ {i} = T ∪ insert i A by ext; simp]
      ring

def hit (E A : Finset V) : ℝ := if (A ∩ E).Nonempty then 1 else 0

variable [Fintype V]
def cost (p g : Finset V → ℝ) := ∑ A, p A * g A
def Dom (p q : Finset V → ℝ) : Prop := ∀ E, cost p (hit E) ≤ cost q (hit E)
def coverage (w : Finset V → ℝ) (A : Finset V) := ∑ E, w E * hit E A

end Cube
end

/-! ## Segment -/
noncomputable section
open Finset
namespace Cube

/-- Glue any transitive interval estimate by subdivision at a finite set of knots. -/
theorem subdivide (s : Finset ℝ) (R : ℝ → ℝ → Prop)
    (join : ∀ a b c, a < b → b < c → R a b → R b c → R a c)
    (atom : ∀ a b, a < b → (∀ x ∈ s, x ≤ a ∨ b ≤ x) → R a b)
    (a b : ℝ) (hab : a < b) : R a b := by
  classical
  suffices aux : ∀ u : Finset ℝ, ∀ a b, a < b →
      (∀ x ∈ s, a < x → x < b → x ∈ u) → R a b from
    aux s a b hab (fun _ h _ _ => h)
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro c d cd h
    apply atom c d cd
    intro x hx
    by_contra! e
    exact notMem_empty x (h x hx e.1 e.2)
  | @insert x u _ ih =>
    intro c d cd h
    by_cases hx : c < x ∧ x < d
    · apply join c x d hx.1 hx.2
      · apply ih c x hx.1
        intro y hy cy yx
        exact (mem_insert.mp (h y hy cy (yx.trans hx.2))).resolve_left yx.ne
      · apply ih x d hx.2
        intro y hy xy yd
        exact (mem_insert.mp (h y hy (hx.1.trans xy) yd)).resolve_left xy.ne'
    · apply ih c d cd
      intro y hy cy yd
      exact (mem_insert.mp (h y hy cy yd)).resolve_left (by rintro rfl; exact hx ⟨cy,yd⟩)

variable {V : Type} [DecidableEq V] [Fintype V]
variable {p q f : Finset V → ℝ}

omit [DecidableEq V] in
lemma cost_mono (hp : ∀ A, 0 ≤ p A) {u v : Finset V → ℝ} (h : ∀ A, u A ≤ v A) :
    cost p u ≤ cost p v :=
  sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A) (hp A)

omit [DecidableEq V] in
lemma cost_nn (hp : ∀ A, 0 ≤ p A) {u : Finset V → ℝ} (h : ∀ A, 0 ≤ u A) :
    0 ≤ cost p u := sum_nonneg fun A _ => mul_nonneg (hp A) (h A)

omit [DecidableEq V] in
lemma cost_sub (p u v : Finset V → ℝ) :
    cost p (fun A => u A - v A) = cost p u - cost p v := by
  simp only [cost, mul_sub, sum_sub_distrib]

omit [DecidableEq V] in
lemma cost_scale (p u : Finset V → ℝ) (a : ℝ) :
    cost p (fun A => a * u A) = a * cost p u := by
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl fun A _ => mul_left_comm _ _ _

/-- Layer cake, using finite threshold tests only. -/
lemma Dom.layers (h : Dom p q) (hp : ∀ A, 0 ≤ p A) (hq : ∀ A, 0 ≤ q A)
    (u v : Finset V → ℝ) (hu : ∀ A, 0 ≤ u A) (hv : ∀ A, 0 ≤ v A)
    (w : ∀ a : ℝ, 0 ≤ a → ∃ E : Finset V,
      (∀ A, a < u A → (A ∩ E).Nonempty) ∧ (∀ A, (A ∩ E).Nonempty → a < v A)) :
    cost p u ≤ cost q v := by
  classical
  let s := univ.image u ∪ univ.image v
  let G := fun a => cost p (fun A => min a (u A)) - cost q (fun A => min a (v A))
  have aux (a b : ℝ) (hab : a < b) : 0 ≤ a → G b ≤ G a := by
    refine subdivide s (fun c d => 0 ≤ c → G d ≤ G c) ?_ ?_ a b hab
    · intro c d e cd _ h₁ h₂ hc
      exact (h₂ (hc.trans cd.le)).trans (h₁ hc)
    intro c d cd hs hc
    obtain ⟨E, h₁,h₂⟩ := w c hc
    have l : cost p (fun A => min d (u A) - min c (u A)) ≤
        cost p (fun A => (d-c) * hit E A) := by
      apply cost_mono hp
      intro A
      rcases le_or_gt (u A) c with ha | ha
      · rw [min_eq_right (ha.trans cd.le), min_eq_right ha, sub_self]
        exact mul_nonneg (sub_nonneg.mpr cd.le) (by unfold hit; split <;> norm_num)
      · rw [hit, ite_eq_left (h₁ A ha), mul_one, min_eq_left ha.le]
        exact sub_le_sub (min_le_left _ _) le_rfl
    have r : cost q (fun A => (d-c) * hit E A) ≤
        cost q (fun A => min d (v A) - min c (v A)) := by
      apply cost_mono hq
      intro A
      unfold hit
      split
      · rename_i he
        have hd := (hs (v A) (mem_union_right _ (mem_image_of_mem v (mem_univ A)))).resolve_left (h₂ A he).not_ge
        rw [min_eq_left hd, min_eq_left (cd.le.trans hd), mul_one]
      · rw [mul_zero]
        exact sub_nonneg.mpr (min_le_min_right _ cd.le)
    rw [cost_sub, cost_scale] at l
    rw [cost_sub, cost_scale] at r
    dsimp [G]
    linarith [mul_le_mul_of_nonneg_left (h E) (sub_nonneg.mpr cd.le)]
  let M := 1 + ∑ A, u A
  have hm : 0 < M := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun A _ => hu A)
  have um (A) : min M (u A) = u A := min_eq_right
    ((single_le_sum (f := u) (fun i _ => hu i) (mem_univ A)).trans (le_add_of_nonneg_left one_pos.le))
  have g := aux 0 M hm le_rfl
  have z : G 0 = 0 := by simp [G, cost, min_eq_left (hu _), min_eq_left (hv _)]
  rw [z] at g
  dsimp [G] at g
  simp_rw [um] at g
  exact (sub_nonpos.mp g).trans (cost_mono hq fun A => min_le_right _ _)

end Cube
end

/-! ## Soft -/
noncomputable section
open Finset
namespace Cube
variable {V : Type} [DecidableEq V] [Fintype V]
variable {p q : Finset V → ℝ}

def soft (w : V → ℝ) (J E A : Finset V) :=
  1 - (1 - hit E A) * Real.exp (-(∑ i ∈ J ∩ A, w i))

/-- Independent tests, by conditioning one bit at a time. -/
lemma Dom.soft_test (h : Dom p q) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (J E : Finset V) :
    cost p (soft w J E) ≤ cost q (soft w J E) := by
  induction J using Finset.induction_on generalizing E with
  | empty => simpa [soft, cost] using h E
  | @insert i J hi ih =>
    let d := Real.exp (-w i)
    have hd : 0 ≤ d := (Real.exp_pos _).le
    have he : 0 ≤ 1 - d := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw i)))
    have aux (A : Finset V) : soft w (insert i J) E A =
        d * soft w J E A + (1-d) * soft w J (insert i E) A := by
      by_cases ha : i ∈ A
      · have e : insert i J ∩ A = insert i (J ∩ A) := by
          ext j; by_cases hj : j = i <;> simp [hj, ha]
        have a : hit (insert i E) A = 1 :=
          ite_eq_left ⟨i,mem_inter.mpr ⟨ha,mem_insert_self ..⟩⟩
        unfold soft
        rw [e, sum_insert (by simp [hi]), neg_add, Real.exp_add, a]
        unfold d
        ring
      · have e (B : Finset V) : insert i B ∩ A = B ∩ A := by
          ext j; by_cases hj : j = i <;> simp [hj, ha]
        have a : hit (insert i E) A = hit E A := by
          unfold hit
          rw [inter_comm A, e, inter_comm E]
        unfold soft
        rw [e, a]
        ring
    have eq (r : Finset V → ℝ) : cost r (soft w (insert i J) E) =
        d * cost r (soft w J E) + (1-d) * cost r (soft w J (insert i E)) := by
      rw [← cost_scale, ← cost_scale]
      simp only [cost, aux, mul_add, sum_add_distrib]
    rw [eq, eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih E) hd)
      (mul_le_mul_of_nonneg_left (ih (insert i E)) he)

lemma Dom.test (h : Dom p q) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (J : Finset V) :
    cost p (fun A => 1 - Real.exp (-(∑ i ∈ J ∩ A, w i))) ≤
    cost q (fun A => 1 - Real.exp (-(∑ i ∈ J ∩ A, w i))) := by
  simpa [soft, hit, cost] using h.soft_test w hw J ∅

lemma soft_lower {x s : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (hs : x ≤ s) :
    11/20 * x ≤ 1 - Real.exp (-s) := by
  have he : (1+x/2)^2 ≤ Real.exp x := by
    have hh := Real.add_one_le_exp (x/2)
    calc
      _ ≤ (Real.exp (x/2))^2 := by gcongr; linarith
      _ = _ := by rw [sq, ← Real.exp_add]; ring_nf
  have hl : 1 ≤ (1-11/20*x) * (1+x/2)^2 := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h1), mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)]
  have hle := hl.trans (mul_le_mul_of_nonneg_left he (show 0 ≤ 1-11/20*x by linarith))
  have hk : Real.exp (-x) ≤ 1-11/20*x := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    exact hle
  linarith [Real.exp_le_exp.mpr (neg_le_neg hs)]

end Cube
end

/-! ## Witness -/
noncomputable section
open Finset
namespace Cube
variable {V : Type} [DecidableEq V] [Fintype V]
variable {f p q : Finset V → ℝ} {T : Finset V} {t σ α : ℝ}

lemma sum_div {I : Type} (s : Finset I) (g : I → ℝ) (a : ℝ) :
    (∑ i ∈ s, g i) / a = ∑ i ∈ s, g i / a := by simp only [div_eq_mul_inv,sum_mul]

def rate (a t : ℝ) := max (a - t) 0 / a

structure Witness (f : Finset V → ℝ) (T : Finset V) (t : ℝ)
    (y : Finset V → V → ℝ) : Prop where
  nn : ∀ A i, 0 ≤ y A i
  supp : ∀ A i, i ∉ A → y A i = 0
  part : ∀ A B, ∑ i ∈ B, y A i ≤ gain f T B
  cap : ∀ A, ∑ i, y A i ≤ t
  mass : ∀ A, t * rate (f A) t ≤ ∑ i, y A i

theorem Target.witness (hf : Target f) (ht : 0 < t) (hT : f T ≤ t) :
    ∃ y, Witness f T t y := by
  choose z hn hs hb ha using hf.greedy T
  let r := fun A => if t ≤ f A then t / f A else 0
  have hr (A) : 0 ≤ r A ∧ r A ≤ 1 := by
    unfold r
    split
    · rename_i h
      have hp := ht.trans_le h
      exact ⟨by positivity, (div_le_one hp).mpr h⟩
    · norm_num
  have sz (A) : ∑ i, z A i = gain f T A := by
    rw [← ha A]
    exact (sum_subset (subset_univ A) fun i _ hi => hs A i hi).symm
  refine ⟨fun A i => r A * z A i, fun A i => mul_nonneg (hr A).1 (hn A i),
    fun A i hi => by simp [hs A i hi], ?_, ?_, ?_⟩
  · intro A B
    rw [← mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun i _ => hn A i) (hr A).2).trans (hb A B)
  · intro A
    rw [← mul_sum, sz]
    apply (mul_le_mul_of_nonneg_left (hf.gain_le T A) (hr A).1).trans
    unfold r
    split
    · rename_i h
      rw [div_mul_cancel₀ t (ht.trans_le h).ne']
    · simpa using ht.le
  · intro A
    rw [← mul_sum, sz]
    unfold r rate
    split
    · rename_i h
      have hl : f A - t ≤ gain f T A := sub_le_sub (hf.mono subset_union_right) hT
      rw [max_eq_left (sub_nonneg.mpr h), ← mul_div_assoc, mul_comm t (f A - t),
        mul_div_assoc, mul_comm (f A - t)]
      exact mul_le_mul_of_nonneg_left hl (div_nonneg ht.le (hf.nn _))
    · rename_i h
      simp [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

def delta (f : Finset V → ℝ) (T : Finset V) (i : V) := gain f T {i}
def avg (p : Finset V → ℝ) (y : Finset V → V → ℝ) (i : V) := cost p (fun A => y A i)
def phi (f q : Finset V → ℝ) (T : Finset V) := cost q (gain f T)
def drift (f q : Finset V → ℝ) (T : Finset V) :=
  cost q fun C => phi f q T - phi f q (T ∪ C)
def load (f q : Finset V → ℝ) (i : V) :=
  cost q fun B => if i ∈ B then 1 / f B else 0

variable {y : Finset V → V → ℝ}

lemma Witness.single (hy : Witness f T t y) (A i) : y A i ≤ delta f T i := by
  simpa [delta] using hy.part A {i}

lemma Witness.lower (hy : Witness f T t y) (hp : ∀ A, 0 ≤ p A) :
    t * cost p (fun A => rate (f A) t) ≤ ∑ i, avg p y i := by
  rw [← cost_scale]
  apply (cost_mono hp hy.mass).trans
  simp only [avg, cost, mul_sum]
  rw [sum_comm]

lemma Target.load_nn (hf : Target f) (hq : ∀ A, 0 ≤ q A) (i) : 0 ≤ load f q i := by
  apply cost_nn hq
  intro A
  split
  · exact div_nonneg one_pos.le (hf.nn _)
  · exact le_rfl

omit [Fintype V] in
lemma Target.drop_nn (hf : Target f) (T B C) : 0 ≤ gain f T B - gain f (T ∪ C) B :=
  (hf.gain_nn _ _).trans (hf.drop T B C)

lemma Target.phi_drop (hf : Target f) (hq : ∀ A, 0 ≤ q A) (T C) :
    0 ≤ phi f q T - phi f q (T ∪ C) :=
  sub_nonneg.mpr (cost_mono hq (hf.diminish subset_union_left))

end Cube
end

/-! ## Drift -/
noncomputable section
open Finset
namespace Cube
variable {V : Type} [DecidableEq V] [Fintype V]
variable {f p q : Finset V → ℝ} {T : Finset V} {t σ α : ℝ}

variable {y : Finset V → V → ℝ}

/-- First use of test domination, for one incoming set. -/
theorem Witness.local_drift (hy : Witness f T t y) (hf : Target f) (hp : ∀ A, 0 ≤ p A)
    (hq : ∀ A, 0 ≤ q A) (h : Dom p q) (B : Finset V) :
    (∑ i ∈ B, avg p y i * delta f T i) / f B ≤
      cost q (fun C => gain f T B - gain f (T ∪ C) B) := by
  let u := fun A => (∑ i ∈ B, y A i * delta f T i) / f B
  have he : (∑ i ∈ B, avg p y i * delta f T i) / f B = cost p u := by
    simp only [u, avg, cost, sum_div, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  apply h.layers hp hq
  · exact fun A => div_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (hy.nn A i) (hf.gain_nn _ _)) (hf.nn B)
  · exact hf.drop_nn T B
  intro a ha
  refine ⟨B.filter (fun i => a < delta f T i), ?_, ?_⟩
  · intro A hA
    by_contra hn
    have le : (∑ i ∈ B, y A i * delta f T i) ≤ f B * a := by
      apply le_trans _ (mul_le_mul_of_nonneg_right ((hy.part A B).trans (hf.gain_le T B)) ha)
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      by_cases hi' : i ∈ A
      · exact mul_le_mul_of_nonneg_left (le_of_not_gt fun hx =>
          hn ⟨i, mem_inter.mpr ⟨hi',mem_filter.mpr ⟨hi,hx⟩⟩⟩) (hy.nn _ _)
      · simp [hy.supp A i hi']
    apply hA.not_ge
    unfold u
    rcases (hf.nn B).eq_or_lt with hz|hz
    · simpa [← hz] using ha
    · exact (div_le_iff₀ hz).mpr (by rwa [mul_comm a])
  · rintro C ⟨i,hi⟩
    obtain ⟨hc,hb⟩ := mem_inter.mp hi
    obtain ⟨hiB,hd⟩ := mem_filter.mp hb
    exact hd.trans_le ((hf.gain_mono T (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨hiB,hc⟩))).trans (hf.drop T B C))

theorem Witness.dissipation (hy : Witness f T t y) (hf : Target f) (hp : ∀ A, 0 ≤ p A)
    (hq : ∀ A, 0 ≤ q A) (h : Dom p q) :
    ∑ i, avg p y i * delta f T i * load f q i ≤ drift f q T := by
  have hl : (∑ i, avg p y i * delta f T i * load f q i) =
      cost q (fun B => (∑ i ∈ B, avg p y i * delta f T i) / f B) := by
    simp only [load, cost, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro B _
    rw [sum_div, mul_sum, ← univ_inter B, ← sum_ite_mem]
    apply sum_congr rfl
    intro i _
    simp only [univ_inter]
    split <;> ring
  rw [hl]
  apply (cost_mono hq (hy.local_drift hf hp hq h)).trans
  have eq (C : Finset V) : phi f q T - phi f q (T ∪ C) =
      cost q (fun B => gain f T B - gain f (T ∪ C) B) := (cost_sub q _ _).symm
  unfold drift
  simp_rw [eq]
  simp only [cost, mul_sum]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun C _ => sum_congr rfl fun B _ => mul_left_comm _ _ _)

end Cube
end

/-! ## Expensive -/
noncomputable section
open Finset
namespace Cube
variable {V : Type} [DecidableEq V] [Fintype V]
variable {f p q : Finset V → ℝ} {T : Finset V} {t σ α : ℝ}

variable {y : Finset V → V → ℝ}

def hot (f q : Finset V → ℝ) (σ t : ℝ) :=
  cost q (fun B => if t < f B / σ then 1 else 0)
def cheap (f q : Finset V → ℝ) (σ t : ℝ) (i : V) :=
  cost q (fun B => if i ∈ B ∧ 0 < f B ∧ f B / σ ≤ t then 1 else 0)

lemma cheap_nn (hq : ∀ B, 0 ≤ q B) (f : Finset V → ℝ) (σ t : ℝ) (i : V) :
    0 ≤ cheap f q σ t i :=
  cost_nn hq fun _ => by split <;> norm_num

lemma cheap_pos_load (hf : Target f) (hq : ∀ B, 0 ≤ q B) (i : V)
    (hc : 0 < cheap f q σ t i) : 0 < load f q i := by
  unfold cheap cost at hc
  have ex : ∃ B, 0 < q B * (if i ∈ B ∧ 0 < f B ∧ f B / σ ≤ t then (1:ℝ) else 0) := by
    by_contra! hn
    exact hc.not_ge (sum_nonpos fun B _ => hn B)
  obtain ⟨B,hB⟩ := ex
  split at hB
  next h =>
    rw [mul_one] at hB
    unfold load cost
    apply lt_of_lt_of_le _ (single_le_sum (fun C _ => mul_nonneg (hq C)
      (by split; exact div_nonneg one_pos.le (hf.nn _); exact le_rfl)) (mem_univ B))
    rw [ite_eq_left h.1]
    exact mul_pos hB (one_div_pos.mpr h.2.1)
  next => simp at hB

/-- Second use of domination. The test includes i with probability 1 - exp(-δᵢ/t). -/
theorem Witness.expensive (hy : Witness f T t y) (hf : Target f) (hp : ∀ A, 0 ≤ p A)
    (hq : ∀ A, 0 ≤ q A) (h : Dom p q) (ht : 0 < t) (σ : ℝ) (J : Finset V)
    (hJ : ∀ i ∈ J, 4 * delta f T i * cheap f q σ t i ≤ avg p y i) :
    (∑ i ∈ J, avg p y i / t) ≤ 10/3 * hot f q σ t := by
  let w := fun i => delta f T i / t
  have hw (i) : 0 ≤ w i := div_nonneg (hf.gain_nn T {i}) ht.le
  let u := fun A => 1 - Real.exp (-(∑ i ∈ J ∩ A, w i))
  have lo (A) : 11/20 * (∑ i ∈ J, y A i / t) ≤ u A := by
    apply soft_lower (sum_nonneg fun i _ => div_nonneg (hy.nn _ _) ht.le)
    · rw [← sum_div, div_le_one ht]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun i _ _ => hy.nn A i).trans (hy.cap A)
    · rw [← sum_ite_mem]
      apply sum_le_sum
      intro i _
      split
      · exact div_le_div_of_nonneg_right (hy.single _ _) ht.le
      · rename_i hi
        simp [hy.supp A i hi]
  have up (B) : u B ≤ (if t < f B / σ then (1:ℝ) else 0) +
      ∑ i ∈ J, w i * (if i ∈ B ∧ 0 < f B ∧ f B / σ ≤ t then 1 else 0) := by
    split
    · apply le_add_of_le_of_nonneg (sub_le_self _ (Real.exp_pos _).le)
      exact sum_nonneg fun i _ => mul_nonneg (hw _) (by split <;> norm_num)
    · rename_i hh
      rw [zero_add]
      apply le_trans (b := ∑ i ∈ J ∩ B, w i)
      · unfold u
        linarith [Real.add_one_le_exp (-(∑ i ∈ J ∩ B, w i))]
      rw [← sum_ite_mem]
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ B
      · rcases (hf.nn B).eq_or_lt with hz|hz
        · have d : delta f T i = 0 := le_antisymm
            (((hf.gain_le T {i}).trans (hf.mono (singleton_subset_iff.mpr hi))).trans hz.ge)
            (hf.gain_nn _ _)
          simp [w,d]
        · simp [hi,hz, le_of_not_gt hh]
      · simp [hi]
  have lc : cost p (fun A => 11/20 * (∑ i ∈ J, y A i / t)) =
      11/20 * (∑ i ∈ J, avg p y i / t) := by
    rw [cost_scale]
    simp only [avg, cost, mul_sum, sum_div, ← mul_div_assoc]
    rw [sum_comm]
  have uc : cost q (fun B => (if t < f B / σ then (1:ℝ) else 0) +
      ∑ i ∈ J, w i * (if i ∈ B ∧ 0 < f B ∧ f B / σ ≤ t then 1 else 0)) =
      hot f q σ t + ∑ i ∈ J, w i * cheap f q σ t i := by
    simp only [hot, cheap, cost, mul_add, sum_add_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun B _ => mul_left_comm _ _ _
  have b := (cost_mono hp lo).trans ((h.test w hw J).trans (cost_mono hq up))
  rw [lc,uc] at b
  have c : 4 * (∑ i ∈ J, w i * cheap f q σ t i) ≤ ∑ i ∈ J, avg p y i / t := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    convert div_le_div_of_nonneg_right (hJ i hi) ht.le using 1
    unfold w
    ring
  linarith

end Cube
end

/-! ## Pointwise -/
noncomputable section
open Finset
namespace Cube
variable {V : Type} [DecidableEq V] [Fintype V]
variable {f p q : Finset V → ℝ} {T : Finset V} {t σ α : ℝ}

lemma young {x d l c : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (_hl : 0 ≤ l) (hc : 0 ≤ c)
    (hp : 0 < c → 0 < l) (ht : 0 < t) (hα : 0 < α) (h : x ≤ 4 * d * c) :
    x / t ≤ α * (x * d * l) + (1/α) * (c / t^2 / l) := by
  rcases hc.eq_or_lt with h0|h0
  · have hx0 : x = 0 := le_antisymm (by simpa [← h0] using h) hx
    simp [hx0,← h0]
  have hL := hp h0
  have hd' : 0 < d ∨ x = 0 := by
    rcases hd.eq_or_lt with he|he
    · right; exact le_antisymm (by simpa [← he] using h) hx
    · exact Or.inl he
  rcases hd' with hp'|rfl
  · have aux (z : ℝ) : x*z ≤ x*d*z^2 + c := by
      apply le_of_mul_le_mul_left _ hp'
      nlinarith [mul_nonneg hx (sq_nonneg (2*d*z-1))]
    have e := aux (α*t*l)
    field_simp
    linarith
  · simp only [zero_div,zero_mul,mul_zero,zero_add]
    positivity

def bill (f q : Finset V → ℝ) (σ t : ℝ) :=
  ∑ i, cheap f q σ t i / t^2 / load f q i

theorem pointwise_bound (hf : Target f) (hp : ∀ A, 0 ≤ p A) (hq : ∀ A, 0 ≤ q A)
    (h : Dom p q) (ht : 0 < t) (hT : f T ≤ t) (hα : 0 < α) (σ : ℝ) :
    cost p (fun A => rate (f A) t) ≤
      α * drift f q T + (1/α) * bill f q σ t + 10/3 * hot f q σ t := by
  obtain ⟨y,hy⟩ := hf.witness ht hT
  let J := univ.filter fun i => 4 * delta f T i * cheap f q σ t i < avg p y i
  have hj : ∀ i ∈ J, 4 * delta f T i * cheap f q σ t i ≤ avg p y i :=
    fun _ hi => (mem_filter.mp hi).2.le
  have bad := hy.expensive hf hp hq h ht σ J hj
  have good := mul_le_mul_of_nonneg_left (hy.dissipation hf hp hq h) hα.le
  apply le_trans _ (add_le_add (add_le_add good le_rfl) bad)
  have low : cost p (fun A => rate (f A) t) ≤ ∑ i, avg p y i / t := by
    rw [← sum_div,le_div_iff₀ ht,mul_comm]
    exact hy.lower hp
  apply low.trans
  unfold bill
  rw [mul_sum,mul_sum,← sum_add_distrib,← univ_inter J,← sum_ite_mem,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hx : 0 ≤ avg p y i := cost_nn hp fun A => hy.nn A i
  have hd : 0 ≤ delta f T i := hf.gain_nn _ _
  have hl := hf.load_nn hq i
  have hc := cheap_nn hq f σ t i
  split
  · exact le_add_of_nonneg_left (by positivity)
  · rename_i hi
    rw [add_zero]
    exact young hx hd hl hc (fun e => cheap_pos_load hf hq i e) ht hα
      (le_of_not_gt fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩))
end Cube
end

/-! ## Interval -/
noncomputable section
open Finset
namespace Cube
variable {V : Type} [DecidableEq V] [Fintype V]
variable {f p q : Finset V → ℝ} {T : Finset V} {t σ α : ℝ}

def tail (v a : ℝ) := max (v-a) 0 ^ 2 / (2*v)
def fuel (f p : Finset V → ℝ) (a : ℝ) := cost p (fun A => tail (f A) a)
def excess (f q : Finset V → ℝ) (σ a : ℝ) :=
  cost q (fun B => max (f B / σ - a) 0)
def credit (f q : Finset V → ℝ) (σ a : ℝ) (i : V) :=
  cost q (fun B => if i ∈ B ∧ 0 < f B then 1 / max (f B / σ) a else 0)
def reserve (f q : Finset V → ℝ) (σ a : ℝ) := ∑ i, credit f q σ a i / load f q i

variable {a b v : ℝ}

lemma tail_mid (hab : a < b) (hv : v ≤ a ∨ b ≤ v) :
    tail v a - tail v b = (b-a) * rate v ((a+b)/2) := by
  unfold tail rate
  rcases hv with h|h
  · simp [max_eq_right (show v-a ≤ 0 by linarith),max_eq_right (show v-b ≤ 0 by linarith),
          max_eq_right (show v-(a+b)/2 ≤ 0 by linarith)]
  · rw [max_eq_left (show 0 ≤ v-a by linarith), max_eq_left (show 0 ≤ v-b by linarith),
        max_eq_left (show 0 ≤ v-(a+b)/2 by linarith), div_eq_mul_inv, div_eq_mul_inv,
        div_eq_mul_inv, mul_inv]
    ring

lemma excess_mid (hab : a < b) (hv : v ≤ a ∨ b ≤ v) :
    max (v-a) 0 - max (v-b) 0 = (b-a) * (if (a+b)/2 < v then 1 else 0) := by
  rcases hv with h|h
  · simp [max_eq_right (show v-a ≤ 0 by linarith), max_eq_right (show v-b ≤ 0 by linarith),
      show ¬(a+b)/2 < v by linarith]
  · rw [max_eq_left (show 0 ≤ v-a by linarith), max_eq_left (show 0 ≤ v-b by linarith),
        ite_eq_left (show (a+b)/2 < v by linarith)]
    ring

lemma reciprocal_mid (hab : a < b) (hv : v ≤ a ∨ b ≤ v) (hv0 : 0 < v) :
    (b-a) * ((if v ≤ (a+b)/2 then 1 else 0) / ((a+b)/2)^2) ≤
    1 / max v a - 1 / max v b := by
  rcases hv with h|h
  · have ha := hv0.trans_le h
    have hb := ha.trans hab
    rw [max_eq_right h,max_eq_right (h.trans hab.le),ite_eq_left (show v ≤ (a+b)/2 by linarith)]
    have ht : 0 < (a+b)/2 := by positivity
    have he : 1/a-1/b = (b-a)/(a*b) := by field_simp
    rw [he, ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by positivity)
    nlinarith [sq_nonneg (a-b)]
  · rw [max_eq_left (hab.le.trans h),max_eq_left h,ite_eq_right (show ¬v ≤ (a+b)/2 by linarith)]
    simp

lemma reserve_mid (hf : Target f) (hq : ∀ A, 0 ≤ q A) (hs : 0 < σ) (hab : a < b)
    (h : ∀ B, f B / σ ≤ a ∨ b ≤ f B / σ) :
    (b-a) * bill f q σ ((a+b)/2) ≤ reserve f q σ a - reserve f q σ b := by
  unfold bill reserve
  rw [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_div_assoc,← sub_div]
  apply div_le_div_of_nonneg_right _ (hf.load_nn hq i)
  unfold credit cheap
  rw [← cost_sub]
  have divc (g : Finset V → ℝ) (s : ℝ) : cost q g / s = cost q (fun B => g B / s) := by
    simp only [cost,sum_div,mul_div_assoc]
  rw [divc,← cost_scale]
  apply cost_mono hq
  intro B
  by_cases hb : i ∈ B ∧ 0 < f B
  · simp only [hb.1, hb.2, true_and, ite_true]
    exact reciprocal_mid hab (h B) (div_pos hb.2 hs)
  · have he : ¬ (i ∈ B ∧ 0 < f B ∧ f B / σ ≤ (a+b)/2) := fun hu => hb ⟨hu.1,hu.2.1⟩
    simp [hb,he]

def budget (f p q : Finset V → ℝ) (α σ a : ℝ) :=
  fuel f p a - (1/α) * reserve f q σ a - (10/3) * excess f q σ a

/-- Exact midpoint quadrature for the two piecewise-linear rates. For the
    reciprocal-square term, convexity gives the required inequality. -/
theorem interval (hf : Target f) (hp : ∀ A, 0 ≤ p A) (hq : ∀ A, 0 ≤ q A)
    (h : Dom p q) (hα : 0 < α) (hs : 0 < σ) (ha : f T ≤ a) (hab : a < b) :
    budget f p q α σ a - budget f p q α σ b ≤ (b-a) * (α * drift f q T) := by
  classical
  let knots := univ.image f ∪ univ.image (fun A => f A / σ)
  let G := budget f p q α σ
  suffices u : f T ≤ a → G a - G b ≤ (b-a) * (α * drift f q T) from u ha
  refine subdivide knots (fun x y => f T ≤ x → G x - G y ≤ (y-x) * (α * drift f q T))
    ?_ ?_ a b hab
  · intro x y z xy yz h₁ h₂ hx
    linarith [h₁ hx,h₂ (hx.trans xy.le)]
  intro x y hxy hk hx
  have k₁ (B) : f B ≤ x ∨ y ≤ f B :=
    hk _ (mem_union_left _ (mem_image_of_mem f (mem_univ B)))
  have k₂ (B) : f B / σ ≤ x ∨ y ≤ f B / σ :=
    hk _ (mem_union_right _ (mem_image_of_mem (fun A => f A / σ) (mem_univ B)))
  have h1 : fuel f p x - fuel f p y = (y-x) * cost p (fun A => rate (f A) ((x+y)/2)) := by
    unfold fuel
    rw [← cost_sub, ← cost_scale]
    exact congrArg (cost p) (funext fun B => tail_mid hxy (k₁ B))
  have h2 : excess f q σ x - excess f q σ y = (y-x) * hot f q σ ((x+y)/2) := by
    unfold excess hot
    rw [← cost_sub, ← cost_scale]
    exact congrArg (cost q) (funext fun B => excess_mid hxy (k₂ B))
  have h3 := mul_le_mul_of_nonneg_left (reserve_mid hf hq hs hxy k₂) (one_div_pos.mpr hα).le
  have h4 := mul_le_mul_of_nonneg_left (pointwise_bound hf hp hq h
    (show 0 < (x+y)/2 by linarith [hf.nn T]) (show f T ≤ (x+y)/2 by linarith) hα σ)
    (sub_nonneg.mpr hxy.le)
  dsimp [G,budget]
  linarith only [h1,h2,h3,h4]

end Cube
end

/-! ## Farkas -/
noncomputable section
open Finset
namespace Cube
variable {V : Type} [DecidableEq V] [Fintype V]
variable {f p q : Finset V → ℝ} {T : Finset V} {t σ α : ℝ}

abbrev Pair (V : Type) := (Finset V → ℝ) × (Finset V → ℝ)

def gap (a b : Finset V → ℝ) (z : Pair V) := cost z.1 a - cost z.2 b
def ok (S : Finset (Finset V)) (z : Pair V) : Prop :=
  (∀ A, 0 ≤ z.1 A) ∧ (∀ A, 0 ≤ z.2 A) ∧ ∀ E ∈ S, gap (hit E) (hit E) z ≤ 0

def mix (c d : ℝ) (x y : Pair V) : Pair V :=
  (fun i => c*x.1 i + d*y.1 i, fun i => c*x.2 i + d*y.2 i)

omit [DecidableEq V] in
lemma gap_mix (a b : Finset V → ℝ) (c d : ℝ) (x y : Pair V) :
    gap a b (mix c d x y) = c*gap a b x + d*gap a b y := by
  simp only [gap, mix, cost, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

lemma ok_mix {S : Finset (Finset V)} {x y : Pair V} (hx : ok S x) (hy : ok S y)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) : ok S (mix c d x y) := by
  refine ⟨fun A => add_nonneg (mul_nonneg hc (hx.1 A)) (mul_nonneg hd (hy.1 A)),
    fun A => add_nonneg (mul_nonneg hc (hx.2.1 A)) (mul_nonneg hd (hy.2.1 A)), ?_⟩
  intro E he
  rw [gap_mix]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (hx.2.2 E he))
    (mul_nonpos_of_nonneg_of_nonpos hd (hy.2.2 E he))

omit [DecidableEq V] in
lemma gap_shift (a b g : Finset V → ℝ) (c : ℝ) (x : Pair V) :
    gap (fun i => a i - c*g i) (fun i => b i - c*g i) x =
    gap a b x - c * gap g g x := by
  unfold gap
  rw [cost_sub, cost_sub, cost_scale, cost_scale]
  ring

/-- Eliminate one hitting constraint. The chosen weight satisfies every
    lower and upper bound by mixing two dual certificates. -/
theorem eliminate {a b : Finset V → ℝ} {S : Finset (Finset V)} {E : Finset V}
    (h : ∀ z, ok (insert E S) z → gap a b z ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z, ok S z → gap a b z ≤ c * gap (hit E) (hit E) z := by
  let g := hit E
  let d := gap g g
  have neg (z) (hz : ok S z) (hd : d z ≤ 0) : gap a b z ≤ 0 := by
    apply h
    refine ⟨hz.1,hz.2.1,?_⟩
    intro F hF
    rcases mem_insert.mp hF with rfl|hF
    · exact hd
    · exact hz.2.2 F hF
  by_cases he : E.Nonempty
  case neg =>
    refine ⟨0,le_rfl,fun z hz => ?_⟩
    rw [zero_mul]
    apply neg z hz
    simp [d,g,gap,hit,not_nonempty_iff_eq_empty.mp he,cost]
  let L : Set ℝ := insert 0 {r | ∃ x, ok S x ∧ 0 < d x ∧ gap a b x / d x = r}
  have h0 : (0:ℝ) ∈ L := Set.mem_insert _ _
  have bound (y) (hy : ok S y) (dy : d y < 0) : ∀ r ∈ L, r ≤ gap a b y / d y := by
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | ⟨x,hx,dx,rfl⟩
    · exact div_nonneg_of_nonpos (neg y hy dy.le) dy.le
    have hm : d (mix (-d y) (d x) x y) ≤ 0 := by
      change gap g g _ ≤ _
      rw [gap_mix]
      change -d y * d x + d x * d y ≤ 0
      exact le_of_eq (by ring)
    have hh := neg _ (ok_mix hx hy (neg_nonneg.mpr dy.le) dx.le) hm
    rw [gap_mix] at hh
    rw [le_div_iff_of_neg dy, div_mul_eq_mul_div, le_div_iff₀ dx]
    linarith
  have hb : BddAbove L := by
    let z : Pair V := (fun _ => 0, fun A => if A = E then 1 else 0)
    have hz : ok S z := by
      refine ⟨fun _ => le_rfl, fun _ => by dsimp [z]; split <;> norm_num, ?_⟩
      intro F _
      simp [gap,cost,z,ite_mul]
      unfold hit
      split <;> norm_num
    have hd : d z < 0 := by simp [d,g,gap,cost,z,ite_mul]; simp [hit,he]
    exact ⟨_,fun _ hr => bound z hz hd _ hr⟩
  refine ⟨sSup L, le_csSup hb h0, fun z hz => ?_⟩
  change gap a b z ≤ sSup L * d z
  rcases lt_trichotomy (d z) 0 with h₁|h₁|h₁
  · exact (le_div_iff_of_neg h₁).mp (csSup_le ⟨0,h0⟩ (bound z hz h₁))
  · rw [h₁,mul_zero]
    exact neg z hz h₁.le
  · exact (div_le_iff₀ h₁).mp (le_csSup hb (Set.mem_insert_of_mem _
      (show gap a b z / d z ∈ {r | ∃ x, ok S x ∧ 0 < d x ∧ gap a b x / d x = r}
        from ⟨z,hz,h₁,rfl⟩)))

theorem cover_dual (a b : Finset V → ℝ) (S : Finset (Finset V))
    (h : ∀ z, ok S z → gap a b z ≤ 0) :
    ∃ w : Finset V → ℝ, (∀ E, 0 ≤ w E) ∧ ∀ A, a A ≤ coverage w A ∧ coverage w A ≤ b A := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun A => ?_⟩
    let v := fun B => if B = A then (1:ℝ) else 0
    have hn (B) : 0 ≤ v B := by unfold v; split <;> norm_num
    have l := h (v,fun _ => 0) ⟨hn,fun _ => le_rfl,by simp⟩
    have r := h (fun _ => 0,v) ⟨fun _ => le_rfl,hn,by simp⟩
    simpa [gap,cost,coverage,v,ite_mul] using And.intro l r
  | @insert E S _ ih =>
    obtain ⟨c,hc,hz⟩ := eliminate h
    obtain ⟨w,hw,hw'⟩ := ih (fun A => a A - c * hit E A) (fun A => b A - c * hit E A)
      (fun z hq => by rw [gap_shift]; exact sub_nonpos.mpr (hz z hq))
    refine ⟨fun F => w F + if F = E then c else 0,
      fun F => add_nonneg (hw F) (by split; exact hc; exact le_rfl), fun A => ?_⟩
    simp only [coverage,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    have ⟨l,r⟩ := hw' A
    unfold coverage at l r
    constructor <;> linarith

theorem farkas (a b : Finset V → ℝ)
    (h : ∀ p q, (∀ A, 0 ≤ p A) → (∀ A, 0 ≤ q A) → Dom p q → cost p a ≤ cost q b) :
    ∃ w : Finset V → ℝ, (∀ E, 0 ≤ w E) ∧ ∀ A, a A ≤ coverage w A ∧ coverage w A ≤ b A := by
  apply cover_dual a b univ
  intro z hz
  exact sub_nonpos.mpr (h _ _ hz.1 hz.2.1 fun E => sub_nonpos.mp (hz.2.2 E (mem_univ _)))
end Cube
end

/-! ## Walk -/
noncomputable section
open Finset
namespace Cube
variable {V : Type} [DecidableEq V] [Fintype V]
variable {f p q : Finset V → ℝ} {T : Finset V} {t σ α : ℝ}

lemma end_budget (hf : Target f) (hq : ∀ A, 0 ≤ q A) (hα : 0 < α) (_hs : 0 < σ)
    (p : Finset V → ℝ) :
    budget f p q α σ (f univ) ≤ 0 := by
  have h1 : fuel f p (f univ) = 0 := by
    have he (A) : tail (f A) (f univ) = 0 := by
      simp [tail,max_eq_right (sub_nonpos.mpr (hf.mono (subset_univ A)))]
    simp [fuel,cost,he]
  have h2 : 0 ≤ reserve f q σ (f univ) := by
    apply sum_nonneg
    intro i _
    apply div_nonneg _ (hf.load_nn hq _)
    apply cost_nn hq
    intro A
    split
    · exact div_nonneg one_pos.le (le_max_of_le_right (hf.nn univ))
    · exact le_rfl
  have h3 : 0 ≤ excess f q σ (f univ) := cost_nn hq fun _ => le_max_right _ _
  unfold budget
  rw [h1]
  linarith [mul_nonneg (one_div_pos.mpr hα).le h2]

/-- A finite maximum principle for the residual process. A maximizer with positive
    drift would strictly improve on average. With zero drift it is bounded by the
    terminal value. H may be any strict upper bound on the incoming cost. -/
theorem maximum_principle (hf : Target f) (hq : ∀ A, 0 ≤ q A)
    {H : ℝ} (hH : cost q f < H) (hα : 0 < α)
    (G : ℝ → ℝ) (last : G (f univ) ≤ 0)
    (step : ∀ T b, f T < b → G (f T) - G b ≤ (b - f T) * (α * drift f q T)) :
    G 0 ≤ α * H * cost q f := by
  let F := fun T => G (f T) - α * H * phi f q T
  obtain ⟨U,_,hu⟩ := univ.exists_max_image F univ_nonempty
  have hH0 := (cost_nn hq hf.nn).trans hH.le
  have hd : 0 ≤ drift f q U := cost_nn hq (hf.phi_drop hq U)
  have bound (b) (hb : f U ≤ b) :
      G (f U) - G b ≤ (α * drift f q U) * (b - f U) := by
    rcases hb.eq_or_lt with rfl|hb
    · simp
    · rw [mul_comm]; exact step U b hb
  have local_bound (C) :
      (α*H) * (phi f q U - phi f q (U ∪ C)) ≤ (α * drift f q U) * f C := by
    have hm := hu (U ∪ C) (mem_univ _)
    dsimp [F] at hm
    have he := bound (f (U ∪ C)) (hf.mono subset_union_left)
    have hle := mul_le_mul_of_nonneg_left (hf.gain_le U C) (mul_nonneg hα.le hd)
    unfold gain at hle
    linarith only [hm,he,hle]
  have agg := cost_mono hq local_bound
  rw [cost_scale, cost_scale] at agg
  change α * H * drift f q U ≤ _ at agg
  have hz : drift f q U = 0 := by
    by_contra hn
    have pos := mul_pos hα (hd.lt_of_ne (Ne.symm hn))
    linarith only [agg, mul_lt_mul_of_pos_left hH pos]
  have l := bound (f univ) (hf.mono (subset_univ U))
  rw [hz] at l
  have hh : 0 ≤ phi f q U := cost_nn hq (hf.gain_nn U)
  have he : phi f q ∅ = cost q f := by simp [phi,cost,gain,hf.empty]
  have i := hu ∅ (mem_univ _)
  dsimp [F] at i
  rw [hf.empty,he] at i
  linarith only [i,l,last,mul_nonneg (mul_nonneg hα.le hH0) hh]

lemma fuel_zero (f p : Finset V → ℝ) (hf : Target f) :
    fuel f p 0 = 1/2 * cost p f := by
  unfold fuel
  rw [← cost_scale]
  apply congrArg (cost p)
  funext A
  simp only [tail,sub_zero,max_eq_left (hf.nn A)]
  rcases (hf.nn A).eq_or_lt with e|e
  · simp [← e]
  · field_simp

lemma excess_zero (hf : Target f) (q : Finset V → ℝ) (hs : 0 < σ) :
    excess f q σ 0 = 1/σ * cost q f := by
  unfold excess
  rw [← cost_scale]
  apply congrArg (cost q)
  funext B
  rw [sub_zero,max_eq_left (div_nonneg (hf.nn B) hs.le)]
  ring

lemma reserve_zero (hf : Target f) (hq : ∀ A, 0 ≤ q A) (hs : 0 < σ) :
    reserve f q σ 0 ≤ Fintype.card V * σ := by
  calc
    _ ≤ ∑ _i : V, σ := by
      apply sum_le_sum
      intro i _
      have he : credit f q σ 0 i = σ * load f q i := by
        unfold credit load
        rw [← cost_scale]
        apply congrArg (cost q)
        funext B
        by_cases hi : i ∈ B
        · rcases (hf.nn B).eq_or_lt with hz|hz
          · simp [← hz]
          · simp only [hi,hz, true_and, ite_true,max_eq_left (div_nonneg hz.le hs.le)]
            field_simp
        · simp [hi]
      rw [he]
      rcases (hf.load_nn hq i).eq_or_lt with e|e
      · simpa [← e] using hs.le
      · rw [mul_div_cancel_right₀ _ e.ne']
    _ = _ := by simp

theorem dual_parameters (hf : Target f) (hp : ∀ A, 0 ≤ p A) (hq : ∀ A, 0 ≤ q A)
    (h : Dom p q) {H : ℝ} (hH : cost q f < H) (hα : 0 < α) (hs : 0 < σ) :
    1/2 * cost p f ≤ α * H * cost q f + (1/α) * (Fintype.card V * σ) +
      (10/3) * (1/σ * cost q f) := by
  have g := maximum_principle hf hq hH hα (budget f p q α σ) (end_budget hf hq hα hs p)
    (fun _ _ hb => interval hf hp hq h hα hs le_rfl hb)
  unfold budget at g
  rw [fuel_zero f p hf,excess_zero hf q hs] at g
  linarith only [g, mul_le_mul_of_nonneg_left (reserve_zero hf hq hs) (one_div_pos.mpr hα).le]

end Cube
end

/-! ## CubeRoot -/
noncomputable section
open Finset
namespace Cube
variable {V : Type} [DecidableEq V] [Fintype V]
variable {f p q : Finset V → ℝ} {T : Finset V} {t σ α : ℝ}

/-- Parameter optimization. No division by a possibly zero q-cost. -/
lemma optimize {r n P Q : ℝ} (hr : 0 < r) (hn : r^3 = n) (hq : 0 ≤ Q)
    (h : ∀ H α σ : ℝ, Q < H → 0 < α → 0 < σ →
      1/2 * P ≤ α * H * Q + (1/α) * (n * σ) + 10/3 * (1/σ * Q)) :
    P ≤ 9 * r * Q := by
  by_contra! hP
  let H := P / (9*r)
  have hH : Q < H := (lt_div_iff₀ (by positivity : 0 < 9*r)).mpr (by linarith)
  have h0 := hq.trans_lt hH
  have h1 := h H (3*r/(2*H)) (2/r) hH (by positivity) (by positivity)
  rw [← hn] at h1
  have e : 3*r/(2*H)*H*Q + (1/(3*r/(2*H))) * (r^3 * (2/r)) + 10/3 * (1/(2/r)*Q)
      = 3/2*r*Q + 4/3*r*H + 5/3*r*Q := by field_simp; ring
  rw [e] at h1
  have ep : P = 9*r*H := by unfold H; field_simp
  linarith only [ep,h1,hP]

theorem hitting_bound (hf : Target f) (hn : 0 < Fintype.card V)
    (hp : ∀ A, 0 ≤ p A) (hq : ∀ A, 0 ≤ q A) (h : Dom p q) :
    cost p f ≤ 9 * (Fintype.card V : ℝ) ^ ((1:ℝ) / 3) * cost q f := by
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have he : ((Fintype.card V : ℝ) ^ ((1:ℝ) / 3))^3 = (Fintype.card V : ℝ) := by
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
  exact optimize (by positivity) he (cost_nn hq hf.nn)
    (fun _ _ _ H a s => dual_parameters hf hp hq h H a s)

/-- Theorem 1, all subsets simultaneously. The hit coefficients are nonnegative
    and fixed before A is chosen. Nonnegativity of f follows from the first two
    assumptions. -/
theorem all_sets (f : Finset V → ℝ) (hn : 0 < Fintype.card V) (h0 : f ∅ = 0)
    (hm : ∀ ⦃A B⦄, A ⊆ B → f A ≤ f B)
    (hs : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) :
    ∃ w : Finset V → ℝ, (∀ E, 0 ≤ w E) ∧
      ∀ A, f A ≤ coverage w A ∧
        coverage w A ≤ 9 * (Fintype.card V : ℝ)^((1:ℝ)/3) * f A := by
  have hf : Target f := ⟨h0,fun h => hm h,hs⟩
  apply farkas f (fun B => 9 * (Fintype.card V : ℝ)^((1:ℝ)/3) * f B)
  intro p q hp hq h
  rw [cost_scale]
  exact hitting_bound hf hn hp hq h

end Cube
end
