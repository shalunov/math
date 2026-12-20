module
public import SKAnnealed

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

def Q (p : History n) (t v : ℝ) := overlap (spinPath p t) (spinPath p v)

theorem Q_symm (p : History n) (t v : ℝ) : Q p t v = Q p v t := by
  unfold Q overlap
  simp only [mul_comm]

theorem Q_diag (hn : 0 < n) (p : History n) (t : ℝ) : Q p t t = 1 := by
  have e (i : Fin n) : s (spinPath p t) i * s (spinPath p t) i = 1 := by
    unfold s;split <;> norm_num
  simp only [Q,overlap,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,div_self (by positivity : (n:ℝ) ≠ 0)]

theorem Q_meas (n : ℕ) (t v : ℝ) : Measurable (fun p : History n => Q p t v) :=
  (measurable_of_finite (fun z : Cube n × Cube n => overlap z.1 z.2)).comp
    (((measurable_pi_apply t).comp spin_meas).prodMk ((measurable_pi_apply v).comp spin_meas))

theorem Q_lag (p : History n) (t v : ℝ) : Q p t (t+v) = sampleY p t v := rfl

theorem single_flip (i : Fin n) (x y : Cube n) :
    |overlap x y - overlap (flip i x) y| ≤ 2 / n := by
  rw [overlap,overlap,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_eq_single i]
  · simp only [s,Micro.flip,if_true]
    cases a : x i <;> cases b : y i <;> norm_num
  · intro j _ h;simp [s,Micro.flip,h]
  · simp

theorem tape_change (β t v : ℝ) (tv : t ≤ v) (y : Cube n) {k : ℕ} {r : ℝ}
    {w : Tape n k} (hw : valid β r k w) (x : Cube n) :
    |overlap (pathAt t x k w) y - overlap (pathAt v x k w) y| ≤
      2 * (flips (Ioc t v) k w:ℝ) / n := by
  induction k generalizing x r with
  | zero => simp [pathAt,flips]
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    simp only [valid] at hw
    have h := ih hw.2.2 (flip w.1 x)
    simp only [pathAt,flips,Set.mem_Ioc]
    by_cases q : v < w.2.1
    · simp only [if_pos q,if_pos (tv.trans_lt q),sub_self,abs_zero]
      positivity
    rw [if_neg q]
    by_cases g : t < w.2.1
    · rw [if_pos g,if_pos (And.intro g (not_lt.mp q)),Nat.cast_add,Nat.cast_one]
      rw [path_initial hw.2.2 g.le] at h
      exact (abs_sub_le _ _ _).trans ((add_le_add (single_flip w.1 x y) h).trans_eq (by ring))
    simp only [g,false_and,if_false,zero_add]
    exact h

theorem flips_mono {I J : Set ℝ} (h : I ⊆ J) (k : ℕ) (w : Tape n k) :
    flips I k w ≤ flips J k w := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    simp only [flips]
    exact Nat.add_le_add (by split_ifs with u v <;> first | omega | exact (v (h u)).elim) (ih w.2.2)

theorem cell_change (hn : 0 < n) (p : History n) {β a b t v r : ℝ}
    (hw : valid β 0 p.count p.tape) (ht : t ∈ Icc a b) (hv : v ∈ Icc a b)
    (hc : (Jumps (Ioc a b) p:ℝ) ≤ n*r) (u : ℝ) : |Q p t u - Q p v u| ≤ 2*r := by
  wlog tv : t ≤ v generalizing t v
  · rw [abs_sub_comm];exact this hv ht (le_of_not_ge tv)
  refine (tape_change β t v tv (spinPath p u) hw p.start).trans ?_
  have q := (Nat.cast_le (α := ℝ)).mpr (flips_mono (Ioc_subset_Ioc ht.1 hv.2) p.count p.tape)
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith [q.trans hc]

-- REPORTS
end SK
end
end
#check SK.Q_symm
#print axioms SK.Q_symm
#check SK.Q_diag
#print axioms SK.Q_diag
#check SK.Q_meas
#print axioms SK.Q_meas
#check SK.Q_lag
#print axioms SK.Q_lag
#check SK.single_flip
#print axioms SK.single_flip
#check SK.tape_change
#print axioms SK.tape_change
#check SK.flips_mono
#print axioms SK.flips_mono
#check SK.cell_change
#print axioms SK.cell_change
