import RR.Radius
import RR.Closure
open MeasureTheory Set Filter
open scoped Classical Topology
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Enum RR.Transport
namespace RR.Cube
noncomputable section

def realCuts (I : ℕ → ℝ) : Record := {k |
  let t := (dd k : ℝ)*I (ii k) + vv k - uu k
  0 < if side k = 0 then t else -t}

theorem real_low (I : ℕ → ℝ) (i d u v : ℕ) :
    code i d u v 0 ∈ realCuts I ↔ (u : ℝ) < d * I i + v := by
  simp [realCuts,ii,dd,uu,vv,side,code]

theorem real_high (I : ℕ → ℝ) (i d u v : ℕ) :
    code i d u v 1 ∈ realCuts I ↔ (d : ℝ) * I i + v < u := by
  simp [realCuts,ii,dd,uu,vv,side,code]

def scale (n : ℕ) := (n+1)*2^n
def err (n : ℕ) := 2*(n+1)
def total (d n : ℕ) := ∑ j ∈ Finset.range n, seq d j

def valid (X : Record) (n d : ℕ) := ∀ j < n,
  code j (scale n) (seq d j) 1 0 ∈ X ∧
  code j (scale n) (seq d j + 1) 0 1 ∈ X

def enough (k n d : ℕ) :=
  let a := scale n * uu k
  let b := dd k * total d n + scale n * vv k
  let e := dd k * err n
  (side k = 0 ∧ a+e < b) ∨ (side k ≠ 0 ∧ b+e < a)

def sumTest (X : Record) (k : ℕ) := ∃ n d, valid X n d ∧ enough k n d

theorem total_num {f g : ℕ → ℕ} (a : Num f) (b : Num g) : Num (fun i => total (f i) (g i)) := by
  intro O
  apply loop total (fun d n v => v + seq d n)
    (by simpa [total] using (ActualTotalRecursiveIn.zero (O:=O))) _ _ (a O) (b O)
  · exact .sum (projR .right) (seq_num (fun _ => .left) (fun _ => projL .right) _)
  intro i n
  exact Finset.sum_range_succ _ _

theorem scale_num' {f : ℕ → ℕ} (a : Num f) : Num (fun i => scale (f i)) :=
  fun O => product ((a O).sum (.const 1)) (twoPow (a O))

theorem sum_test : Test sumTest := by
  unfold sumTest
  apply test_ex
  apply test_ex
  apply Test.and
  · unfold valid
    apply test_all (fun _ => projR .left)
    have f := seq_num (f:=fun p => p.unpair.1.unpair.2) (g:=fun p => p.unpair.2)
      (fun _ => projR .left) (fun _ => .right)
    have g := scale_num' (f:=fun p => p.unpair.1.unpair.1.unpair.2)
      (fun _ => projR (projL .left))
    exact (test_mem fun O => .pair .right ((g O).pair ((f O).pair (.pair (.const 1) (.const 0))))).and
      (test_mem fun O => .pair .right ((g O).pair (((f O).sum (.const 1)).pair
        (.pair (.const 0) (.const 1)))))
  apply test_check
  intro O
  have k : ActualTotalRecursiveIn O (fun p => p.unpair.1.unpair.1) := projL .left
  have n : ActualTotalRecursiveIn O (fun p => p.unpair.1.unpair.2) := projR .left
  have c := scale_num' (f:=fun p => p.unpair.1.unpair.2) (fun _ => projR .left) O
  have d := projL (projR k)
  have u := product c (projL (projR (projR k)))
  have v := product c (projL (projR (projR (projR k))))
  have s := (product d (total_num (fun _ => .right) (fun _ => projR .left) O)).sum v
  have e := product d (product (.const 2) (n.sum (.const 1)))
  have h := Check.eq (projR (projR (projR (projR k)))) (.const 0)
  exact (h.and (Check.lt (u.sum e) s)).or (h.not.and (Check.lt (s.sum e) u))

theorem vector (f : ℕ → ℕ) (n : ℕ) : ∃ d, ∀ j < n, seq d j = f j := by
  induction n generalizing f with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨d,h⟩ := ih (fun j => f (j+1))
    refine ⟨Nat.pair (f 0) d,fun j l => ?_⟩
    cases j with
    | zero => simp
    | succ j => simpa using h j (by omega)

variable {z : Point} {L : List (Measure Point)} {τ : ℝ}
theorem valid_exists (z : Point) (L : List (Measure Point)) (τ : ℝ) (n : ℕ) :
    ∃ d, valid (realCuts (term z L τ)) n d := by
  obtain ⟨d,h⟩ := vector (fun j => ⌊(scale n : ℝ)*term z L τ j⌋₊) n
  refine ⟨d,fun j hj => ?_⟩
  rw [real_low,real_high,h j hj]
  have p := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (scale n)) (term_nonneg z L τ j)
  push_cast
  exact ⟨by linarith [Nat.floor_le p],by linarith [Nat.lt_floor_add_one ((scale n : ℝ)*term z L τ j)]⟩

theorem accurate (u : τ ≤ 1) {n d : ℕ} (h : valid (realCuts (term z L τ)) n d) :
    |(scale n : ℝ) * radius z L τ - total d n| ≤ err n := by
  let s := ∑ j ∈ Finset.range n, term z L τ j
  have f : (total d n : ℝ) ≤ (scale n : ℝ)*s+n := by
    unfold total s
    rw [Nat.cast_sum,Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range n, ((scale n : ℝ)*term z L τ j + 1) :=
        Finset.sum_le_sum fun j hj => by
          simpa using ((real_low _ _ _ _ _).mp (h j (Finset.mem_range.mp hj)).1).le
      _ = _ := by simp [Finset.sum_add_distrib]
  have g : (scale n : ℝ)*s ≤ (total d n : ℝ) + n := by
    unfold total s
    rw [Nat.cast_sum,Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range n, ((seq d j : ℝ)+1) :=
        Finset.sum_le_sum fun j hj => by
          simpa using ((real_high _ _ _ _ _).mp (h j (Finset.mem_range.mp hj)).2).le
      _ = _ := by simp [Finset.sum_add_distrib]
  have low : s ≤ radius z L τ :=
    (term_sum z L u).sum_le_tsum _ (fun i _ => term_nonneg _ _ _ _)
  have hi : radius z L τ ≤ s + 1/2^n := tail z L u n
  have w : (scale n : ℝ)*(1/2^n) = (n : ℝ) + 1 := by
    unfold scale
    push_cast
    field_simp
  rw [abs_le]
  unfold err
  push_cast
  have b := Nat.cast_nonneg (α:=ℝ) (scale n)
  constructor <;> linarith [mul_le_mul_of_nonneg_left low b,mul_le_mul_of_nonneg_left hi b]

theorem sum_result (z : Point) (L : List (Measure Point)) (u : τ ≤ 1) (k : ℕ) :
    sumTest (realCuts (term z L τ)) k ↔ k ∈ realCuts (fun _ => radius z L τ) := by
  let t := (dd k : ℝ)*radius z L τ + vv k - uu k
  change sumTest (realCuts (term z L τ)) k ↔ 0 < if side k = 0 then t else -t
  have err_bd (n d : ℕ) (v : valid (realCuts (term z L τ)) n d) :=
    abs_le.mp (accurate u v)
  constructor
  · rintro ⟨n,d,v,w⟩
    have h := err_bd n d v
    have a := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α:=ℝ) (dd k))
    have b := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) (dd k))
    have p : (0 : ℝ) < scale n := by unfold scale; positivity
    unfold enough at w
    dsimp only at w
    apply pos_of_mul_pos_right _ p.le
    unfold t
    rcases w with ⟨q,g⟩|⟨q,g⟩
    · rw [ite_eq_left q]
      exact_mod_cast (show (0:ℝ) < _ from by
        have l : (↑(scale n * uu k + dd k * err n) : ℝ) <
            ↑(dd k * total d n + scale n * vv k) := by exact_mod_cast g
        push_cast at l
        linarith)
    rw [ite_eq_right q]
    have l : (↑(dd k * total d n + scale n * vv k + dd k * err n) : ℝ) <
        ↑(scale n * uu k) := by exact_mod_cast g
    push_cast at l
    linarith
  intro g
  let w := if side k = 0 then t else -t
  have pw : 0 < w := g
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually
    (eventually_gt_atTop (4*(dd k : ℝ)/w)) |>.exists
  have h : 2 * (dd k : ℝ) * err n < (scale n : ℝ) * w := by
    unfold scale err
    push_cast
    linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ pw).mp hn) (show 0 < (n:ℝ)+1 by positivity)]
  obtain ⟨d,v⟩ := valid_exists z L τ n
  refine ⟨n,d,v,?_⟩
  have a := mul_le_mul_of_nonneg_left (err_bd n d v).1 (Nat.cast_nonneg (α:=ℝ) (dd k))
  have b := mul_le_mul_of_nonneg_left (err_bd n d v).2 (Nat.cast_nonneg (α:=ℝ) (dd k))
  unfold w t at h
  unfold enough
  dsimp only
  by_cases q : side k = 0
  · rw [ite_eq_left q] at h
    refine .inl ⟨q,?_⟩
    have g' : (scale n : ℝ)*uu k + dd k*err n < dd k*(total d n : ℝ) + scale n*vv k := by
      linarith
    exact_mod_cast g'
  rw [ite_eq_right q] at h
  refine .inr ⟨q,?_⟩
  have g' : (dd k : ℝ)*total d n + scale n*vv k + dd k*err n < (scale n : ℝ)*uu k := by
    linarith
  exact_mod_cast g'

theorem sum_exact (z : Point) (L : List (Measure Point)) (u : τ ≤ 1) :
    Reduces (realCuts (fun _ => radius z L τ)) (realCuts (term z L τ)) := by
  exact ⟨_,sum_test,Set.ext (sum_result z L u)⟩

end
end RR.Cube
