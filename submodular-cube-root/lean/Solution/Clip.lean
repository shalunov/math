import Solution.Algorithm

/-! ## Excluding tiny rows from a scale

At level s disable every coordinate in any row of label below s/(1000 n).
For such a coordinate the sum bound on the tiny row controls the entire
loss. The resulting witness has bounded scale-normalized coordinates and
its budget uses only pairs of rows meeting at a surviving coordinate.
-/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Fit
variable {I V : Type} [DecidableEq V] [Fintype V] [Fintype I]
  {A : I → Finset V} {v t q : I → ℝ}

def active (A : I → Finset V) (v : I → ℝ) (s : ℝ) (i : V) :=
  ∀ b, i ∈ A b → s ≤ 1000 * (Fintype.card V:ℝ) * v b

def live (A : I → Finset V) (v : I → ℝ) (s : ℝ) (b c : I) :=
  ∃ i ∈ A b ∩ A c, active A v s i

omit [DecidableEq V] [Fintype I] in
lemma clipped_mass (sc : Scales v t) (y : I → V → ℝ)
    (hy : ∀ j i, 0 ≤ y j i) (hr : ∀ j b, ∑ i ∈ A b, y j i ≤ v b / 2)
    (j : I) (h : v j/6 ≤ ∑ i, y j i) :
    v j/7 ≤ ∑ i, if active A v (t j) i then y j i else 0 := by
  let n := (Fintype.card V:ℝ)
  have np : 0 ≤ n := Nat.cast_nonneg _
  have tp := sc.pos j
  have e (i) : y j i - (if active A v (t j) i then y j i else 0) ≤ t j / (1000*n) := by
    split
    · rw [sub_self]
      exact div_nonneg tp.le (by positivity)
    · rename_i bad
      unfold active at bad
      push Not at bad
      obtain ⟨b,hi,ht⟩ := bad
      have u := (single_le_sum (f := y j) (fun k _ => hy j k) hi).trans (hr j b)
      have hn : 0 < n := by
        have h0 := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨i⟩)
        unfold n
        exact_mod_cast h0
      change 1000*n*v b < t j at ht
      rw [sub_zero,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ 1000*n by positivity),ht,tp]
  have total := sum_le_sum (s := univ) fun i _ => e i
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at total
  have small : n * (t j/(1000*n)) ≤ t j/1000 := by
    rcases np.eq_or_lt with hz|hz
    · rw [← hz,zero_mul];positivity
    · exact le_of_eq (by field_simp)
  linarith only [total.trans small,h,sc.low j,tp]

theorem clipped (g : Good A v) (s : Scales v t)
    (hq : ∀ j, 0 ≤ q j) (cq : dot q v ≤ 1) :
    ∃ δ y d, LP A v t q δ y d ∧ (∀ j, v j/7 ≤ ∑ i, y j i) ∧
      (∀ j b, ∑ i ∈ A b, y j i ≤ v b/2) ∧
      (∑ u ∈ levels t, u * (∑ b, q b * ∑ c, q c * d u b c)) ≤ 1 ∧
      (∀ u ∈ levels t, ∀ i, δ u i ≤ u ∧ (¬active A v u i → δ u i = 0)) ∧
      (∀ u ∈ levels t, ∀ b c, d u b c ≤ u ∧ (¬live A v u b c → d u b c = 0)) ∧
      ∀ j i, ¬active A v (t j) i → y j i = 0 := by
  obtain ⟨δ,y,d,h,low,rows,cap⟩ := feasible_margin g s hq cq
  let Y := fun j i => if active A v (t j) i then y j i else 0
  let D := fun u i => if active A v u i then min (δ u i) u else 0
  let P := fun u b c => if live A v u b c then min (d u b c) u else 0
  have tp (u) (hu : u ∈ levels t) : 0 ≤ u := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact (s.pos _).le
  have yn (j i) : 0 ≤ Y j i := by unfold Y;split;exact h.pos _ _;exact le_rfl
  have yl (j i) : Y j i ≤ y j i := by unfold Y;split;exact le_rfl;exact h.pos _ _
  have sub (j) (B : Finset V) : ∑ i ∈ B, Y j i ≤ ∑ i ∈ B, y j i :=
    sum_le_sum fun i _ => yl j i
  have mass (j) : v j/7 ≤ ∑ i, Y j i := clipped_mass s y h.pos rows j (low j)
  have dn (u) (hu : u ∈ levels t) (i) : 0 ≤ D u i := by
    unfold D
    split
    · exact le_min (h.delta _ hu _) (tp _ hu)
    · exact le_rfl
  have pn (u) (hu : u ∈ levels t) (b c) : 0 ≤ P u b c := by
    unfold P
    split
    · exact le_min (h.dpos _ hu _ _) (tp _ hu)
    · exact le_rfl
  have budget : (∑ u ∈ levels t, u * (∑ b, q b * ∑ c, q c * P u b c)) ≤ 1 := by
    refine le_trans ?_ cap
    refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (tp _ hu)
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hq b)
    refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hq c)
    unfold P
    split
    · exact min_le_left _ _
    · exact h.dpos _ hu _ _
  refine ⟨D,Y,P,?_,mass,fun j b => (sub j _).trans (rows j b),budget,?_,?_,?_⟩
  · refine ⟨dn,yn,?_,?_,?_,fun j => (sub j _).trans (h.high j),
      fun j b => (sub j _).trans (h.rows j b),pn,?_,by linarith only [budget]⟩
    · intro j i hi
      simp [Y,h.support j i hi]
    · intro j i
      by_cases ha : active A v (t j) i
      · rw [show Y j i = y j i from ite_eq_left ha,
          show D (t j) i = min (δ (t j) i) (t j) from ite_eq_left ha]
        exact le_min (h.bound j i) ((single_le_sum (f := y j) (fun k _ => h.pos j k)
          (mem_univ i)).trans (h.high j))
      · simp [Y,D,ha]
    · intro j
      linarith only [mass j,s.low j,s.pos j]
    · intro u hu b c i hi
      by_cases ha : active A v u i
      · have hl : live A v u b c := ⟨i,hi,ha⟩
        simp only [D,P,ite_eq_left ha,ite_eq_left hl]
        exact min_le_min (h.pair _ hu _ _ _ hi) le_rfl
      · simpa only [D,ite_eq_right ha] using pn u hu b c
  · intro u hu i
    refine ⟨?_,fun e => ite_eq_right e⟩
    unfold D
    split
    · exact min_le_right _ _
    · exact tp _ hu
  · intro u hu b c
    refine ⟨?_,fun e => ite_eq_right e⟩
    unfold P
    split
    · exact min_le_right _ _
    · exact tp _ hu
  · exact fun _ _ e => ite_eq_right e

end Cube.Fit

