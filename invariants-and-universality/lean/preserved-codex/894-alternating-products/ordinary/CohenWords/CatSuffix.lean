import CohenWords.Rows
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}

/-- The table code is chosen entirely from the table, independent of the
earlier tuple, the programs and the high section used in the estimate. -/
def rowsCode (H : Bin k → Finset (Bin k)) := (table_pairs k H).choose

theorem rows_hit {e f n d : ℕ} {H : Bin k → Finset (Bin k)} (t : d+n+2 ≤ k)
    (a : mass (slots k n d) H ≠ 0) (u : run e (data X) = data V) (v : run f (data X) = data S)
    (b : addr k S ∈ H (addr k V)) : forward C A r e f X (key n d (rowsCode H)) := by
  have s := ((table_pairs k H).choose_spec n d).2
  rw [cat_table u v]
  refine ⟨(s _ _).mpr b,?_⟩
  unfold rowsCode
  simp_rw [s]
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (by unfold credit fairTestBudget;finiteness),credit_real,← measureReal_def]
  apply (bins_bound _).trans
  simp only [depth,key,Nat.unpair_pair]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,supported a]
  exact_mod_cast (slots_cost t).le

def catLoss (A X : Tape) (r e f n d w k : ℕ) :=
    rowRisk (I:=Bin k) (slots k n d) (fun H => ¬ Accepted C w (fun g =>
      forward C A r e f (X ⊔ₜ g) (key n d (rowsCode H))))

theorem cat_bound_N (A X : Tape) (r e f n d w : ℕ)
    {N : ℕ} {g v s : Fin N → Tape} (t : d+n+2 ≤ k)
    (p : ∀ i, Fits (g i) w ∧ program X e (g i) = data (v i) ∧ program X f (g i) = data (s i))
    (z : Function.Injective (fun i => pairCell k (v i) (s i))) :
    catLoss A X r e f n d w k ≤ (1-1/(2:ℝ)^(d+n+2))^N := by
  apply le_trans _ (avoid_realized t v s z)
  unfold catLoss rowRisk
  apply Finset.sum_le_sum
  intro H _
  by_cases m : mass (slots k n d) H = 0
  · simp only [m,ite_self,le_refl]
  split
  · rename_i h
    have a (i) : addr k (s i) ∉ H (addr k (v i)) :=
      fun b => h ⟨g i,(p i).1,rows_hit t m (p i).2.1 (p i).2.2 b⟩
    split
    · exact le_rfl
    · rename_i e;exact (e a).elim
  split
  · exact mass_nonneg _ _
  exact le_rfl

theorem cat_suffix (A X : Tape) (r e f n d w : ℕ) {q : Tape → Prop}
    (t : High C w q) (p : ∀ g, Fits g w → q g → ∃ v s, program X e g = data v ∧
      program X f g = data s ∧ ¬ v ⊔ₜ s ≤ₜ X) :
    Tendsto (catLoss A X r e f n d w) atTop (nhds 0) := by
  have a : 1 ≤ (2:ℝ)^(d+n+2) := one_le_pow₀ (by norm_num)
  have b : 0 ≤ 1-1/(2:ℝ)^(d+n+2) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) a |>.trans (by norm_num))
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one b
    (sub_lt_self (1:ℝ) (by positivity : (0:ℝ) < 1/(2:ℝ)^(d+n+2)))
  apply tendsto_order.mpr
  constructor
  · intro ε h
    unfold catLoss rowRisk
    refine Eventually.of_forall fun _ => h.trans_le (Finset.sum_nonneg fun _ _ => ?_)
    split
    · exact mass_nonneg _ _
    exact le_rfl
  intro ε h
  obtain ⟨N,j⟩ := (u.eventually (gt_mem_nhds h)).exists
  obtain ⟨g,v,s,x,c⟩ := cat_targets t e f p N
  filter_upwards [c,eventually_ge_atTop (d+n+2)] with k l z
  exact (cat_bound_N A X r e f n d w (g:=g) z
    (fun i => ⟨(x i).1,(x i).2.2.1,(x i).2.2.2.1⟩) l).trans_lt j

end CohenWords
