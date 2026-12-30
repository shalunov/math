import FirstJump.Transfer.Interpolation
import FirstJump.Transfer.Names
import FirstJump.Minima

/-!
# Transfer of two open tests

The designated tape need only be left-c.e. and Martin-Löf random. In
particular one may specialize to the minimum of any nonempty effectively
closed class whose minimum is random. Both enumerators are quantified
before the level. Levels start at zero with the book's budget 2^(-n-1).
-/

namespace FirstJump.Transfer
open Set MeasureTheory Filter
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR.Binary (num)
open scoped ENNReal
noncomputable section
variable {y f r z : Tape}

/-- The target intervals are restricted to the open unit interval before
pullback, including at the two exceptional endpoint expansions. -/
theorem Intervals.trim {U : ℕ → Set ℝ} (h : Intervals y U) :
    Intervals y (fun n => U n ∩ Ioo 0 1) := by
  obtain ⟨P,L,D,H,hp,hl,hd,hh,e⟩ := h
  have hi : RC (tapeOracle y) (fun i => min (H i) 1) := by
    apply (RC.branch (hh.le RC.one) hh RC.one).congr
    intro i
    by_cases b : H i ≤ 1
    · simp [b]
    · simp [b,min_eq_right (le_of_not_ge b)]
  refine ⟨P,_,_,_,hp,hl.cut hd,RC.zero,hi,fun n t => ?_⟩
  simp only [mem_inter_iff,e,mem_Ioo,sub_zero,max_lt_iff,lt_min_iff]
  constructor
  · rintro ⟨⟨i,p,u,v⟩,a,b⟩
    exact ⟨i,p,⟨u,a⟩,v,b⟩
  · rintro ⟨i,p,⟨u,a⟩,v,b⟩
    exact ⟨⟨i,p,u,v⟩,a,b⟩

/-- The two interfaces have opposite orientations of the same level equation. -/
theorem levels_iff {U : ℕ → Set Tape} : Levels y U ↔ Minima.UniformOpen y U := by
  constructor <;> rintro ⟨p,h,e⟩ <;> exact ⟨p,h,fun n => (e n).symm⟩

theorem of_minima (h : Minima.LeftCE y r) : LeftCE y r := by
  obtain ⟨a,ha,_,am,t⟩ := h
  exact ⟨_,(RC.nat ha).div (RC.pow2 .id),am,t⟩

def LiteralTests (y f z : Tape) : Prop :=
  ∃ V W : ℕ → Set Tape, Minima.UniformOpen f V ∧ Minima.UniformOpen (jumpTape y) W ∧
    ∀ n, z ∈ V n ∧ V n ⊆ W n ∧ fairHaar (W n) ≤ fairTestBudget n

theorem LiteralTests.tests (h : LiteralTests y f z) : Minima.TwoTests y f z := by
  obtain ⟨V,W,v,w,u⟩ := h
  refine ⟨V,W,v,w,fun n => ⟨(u n).1,?_,(u n).2.2⟩⟩
  rw [sdiff_eq_empty.mpr (u n).2.1,measure_empty]

/-- Lemma 4 in the stronger form allowing any random left-c.e. destination. -/
theorem transfer_leftCE (hf : ActualTuringLe y f) (hr : MartinLofRelative y r)
    (lr : LeftCE y r) (ht : Minima.TwoTests y f r)
    (hz : MartinLofRelative y z) (lz : LeftCE y z) : LiteralTests y f z := by
  obtain ⟨V,W,hv,hw,h⟩ := ht
  have v := levels_iff.mpr hv
  have w := levels_iff.mpr hw
  obtain ⟨a,ra,ha⟩ := normalize lz hz
  obtain ⟨b,rb,hb⟩ := normalize lr hr
  obtain ⟨k,x,rx,g⟩ := comparison ra rb ha hb hr
  let T (U : ℕ → Set Tape) (n : ℕ) :=
    scalar ⁻¹' (move fairHaar scalar (U (n+k+3)) x a (scalar r) (2^k) ∩ Ioo 0 1)
  have hj : ActualTuringLe y (jumpTape y) := le_jumpTape y
  refine ⟨T V,T W,levels_iff.mp (move_effective v (ra.raise hf) (rx.raise hf) ha g).trim.pull,
    levels_iff.mp (move_effective w (ra.raise hj) (rx.raise hj) ha g).trim.pull,fun n => ?_⟩
  obtain ⟨hv,hs,hw⟩ := h (n+k+3)
  have iz : scalar z ∈ Ioo 0 1 :=
    ⟨(binary.range z).1.lt_of_ne (irrational hz).ne_zero.symm,
      (binary.range z).2.lt_of_ne (irrational hz).ne_one⟩
  refine ⟨⟨?_,iz⟩,preimage_mono (inter_subset_inter ?_ (Subset.refl _)),?_⟩
  · obtain ⟨m,d,hd,u⟩ := (binary.dyadic_mem (v.opened _) (off_grid (irrational hr))).mpr hv
    exact move_hit ha g (binary.unit m d).1 (binary.unit m d).2 u
      (fun _ p => hd (binary.inside p)) binary.source_interval
  · rw [move_dyadic (v.opened _),move_dyadic (w.opened _)]
    exact move_mono (binary.dyadic_mono (w.opened _) hs)
  · refine (measure_mono (preimage_mono inter_subset_left)).trans ?_
    refine (binary.source_le (s:=move fairHaar scalar (W (n+k+3)) x a (scalar r) (2^k))
      move_open.measurableSet).trans ?_
    refine (move_cost binary.meas ha g _).trans ?_
    exact (mul_le_mul_right hw _).trans (shift_cost k n)

/-- Lemma 4 with an arbitrary increasing rational name as in the paper. -/
theorem transfer_rational (hf : ActualTuringLe y f) (hr : MartinLofRelative y r)
    (lr : LeftCE y r) (ht : Minima.TwoTests y f r)
    (hz : Minima.RandomMinimum y z) : LiteralTests y f z :=
  transfer_leftCE hf hr lr ht hz.1 (of_minima hz.leftCE)

/-- Lemma 4 for the exact packaged condition (iv) and any designated minimum. -/
theorem transfer (hf : ActualTuringLe y f) (ht : Minima.CommonTest y f)
    (hz : Minima.RandomMinimum y z) :
    ∃ V W : ℕ → Set Tape, Minima.UniformOpen f V ∧ Minima.UniformOpen (jumpTape y) W ∧
      ∀ n, z ∈ V n ∧ V n ⊆ W n ∧ fairHaar (W n) ≤ fairTestBudget n := by
  obtain ⟨r,hr,lr,t⟩ := ht
  exact transfer_rational hf hr (of_minima lr) t hz

/-- Under domination the package's dyadic condition and the paper's
arbitrary rational condition have the same witnesses up to retargeting. -/
theorem commonTest_iff (hf : ActualTuringLe y f) :
    Minima.CommonTest y f ↔
      ∃ r, MartinLofRelative y r ∧ LeftCE y r ∧ Minima.TwoTests y f r := by
  constructor
  · rintro ⟨r,h,l,t⟩
    exact ⟨r,h,of_minima l,t⟩
  · rintro ⟨r,h,l,t⟩
    obtain ⟨m,hm⟩ := Minima.exists_randomMinimum y
    exact ⟨m,hm.1,hm.leftCE,(transfer_rational hf h l t hm).tests⟩

/-- Direct program-level interface for consumers using raw partial
functions. No simulation between the left and right programs occurs. -/
theorem transfer_programs (hf : ActualTuringLe y f) (hr : MartinLofRelative y r)
    (lr : LeftCE y r) (hz : MartinLofRelative y z) (lz : LeftCE y z)
    {p q : ℕ →. ℕ} (hp : Nat.RecursiveIn (tapeOracle f) p)
    (hq : Nat.RecursiveIn (tapeOracle (jumpTape y)) q)
    (h : ∀ n, r ∈ oracleEnumeratedLevel p n ∧
      fairHaar (oracleEnumeratedLevel p n \ oracleEnumeratedLevel q n) = 0 ∧
      fairHaar (oracleEnumeratedLevel q n) ≤ fairTestBudget n) :
    ∃ u w : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle f) u ∧
      Nat.RecursiveIn (tapeOracle (jumpTape y)) w ∧
      ∀ n, z ∈ oracleEnumeratedLevel u n ∧ oracleEnumeratedLevel u n ⊆ oracleEnumeratedLevel w n ∧
        fairHaar (oracleEnumeratedLevel w n) ≤ fairTestBudget n := by
  obtain ⟨V,W,⟨u,hu,eu⟩,⟨w,hw,ew⟩,e⟩ := transfer_leftCE hf hr lr
    ⟨_,_,⟨p,hp,fun _ => rfl⟩,⟨q,hq,fun _ => rfl⟩,h⟩ hz lz
  exact ⟨u,w,hu,hw,fun n => by rw [← eu,← ew]; exact e n⟩

end
end FirstJump.Transfer
