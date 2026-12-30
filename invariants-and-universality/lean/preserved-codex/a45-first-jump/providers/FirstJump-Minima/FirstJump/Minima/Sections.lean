import FirstJump.Minima.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A quantitative section argument for arbitrary two-tape Martin-Löf tests. -/
open Set MeasureTheory Encodable
open Filter hiding join
open scoped ENNReal Classical Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_split split_measurePreserving)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum RR.Transport RR.Binary
namespace FirstJump.Minima
noncomputable section
local notation "R" => ActualTotalRecursiveIn
variable {x y z m : Tape} {K : Set Tape}

open RR.Universal
variable {P : Record → ℕ → Prop}

def rectangle (P : Record → ℕ → Prop) (y : Tape) (k : ℕ) : Set (Tape × Tape) :=
  {p | P (pairInput (graph y) p) k}

theorem rectangle_open (h : Test P) (y : Tape) (k : ℕ) :
    IsOpen (rectangle P y k) := by
  have a (i : ℕ) : IsOpen {p : Tape × Tape | i ∈ graph y} := by
    by_cases t : i ∈ graph y <;> simp [t]
  have b (i : ℕ) : IsOpen {p | i ∈ pairInput (graph y) p} :=
    cols_open (T:=Tape × Tape) (F:=fun p => columns (graph y) (graph p.1)) (G:=fun p => graph p.2)
      (cols_open (T:=Tape × Tape) (F:=fun _ => graph y) (G:=fun p => graph p.1) a
        (graph_open (f:=fun p : Tape × Tape => p.1) continuous_fst))
      (graph_open (f:=fun p : Tape × Tape => p.2) continuous_snd) i
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨s,hs,v⟩ := h.1 k (pairInput (graph y) p) hp
  refine ⟨⋂ i ∈ s, {q | i ∈ pairInput (graph y) q},?_,isOpen_biInter_finset (fun i _ => b i),?_⟩
  · exact fun _ u => v _ fun i hi => mem_iInter₂.mp u i hi
  exact mem_iInter₂.mpr fun _ hi => hs hi

theorem paired_ce (y x : Tape) :
    CE (tapeOracle (join (y,x))) (fun _ => columns (graph y) (graph x)) := by
  have r := col_pair ((graph_iff y _).mpr (join_projects y x).1)
    ((graph_iff x _).mpr (join_projects y x).2)
  obtain ⟨F,f,e⟩ := r
  rw [← e]
  exact f.2 _ _ (graph_ce _)

/-- Level k,n leaves budget 2^-(n+k+2) after dividing by the vertical cap. -/
def idx (k n : ℕ) := n + (n+k+1) + 1

theorem budget_idx (k n : ℕ) :
    fairTestBudget (idx k n) = fairTestBudget n * fairTestBudget (n+k+1) := by
  unfold fairTestBudget idx
  rw [← pow_add,show n + (n+k+1) + 1 + 1 = n + 1 + (n+k+1+1) by omega]

theorem budget_tail (k : ℕ) : (∑' n : ℕ, fairTestBudget (n+k+1)) = fairTestBudget k := by
  unfold fairTestBudget
  simp_rw [Nat.add_assoc,pow_add _ _ (k+(1+1))]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,
    show k+(1+1)=k+1+1 by omega,pow_succ',← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

theorem budget_lt (S : Set Tape) (n : ℕ) :
    fairTestBudget n < fairHaar S ↔ (1 : ℝ) < ((2^(n+1) : ℕ) : ℝ) * fairHaar.real S := by
  rw [← ENNReal.toReal_lt_toReal (by unfold fairTestBudget; finiteness) (measure_ne_top _ _)]
  rw [fairTestBudget,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    inv_pow,← one_div,div_lt_iff₀ (by positivity),mul_comm]
  simp only [measureReal_def,Nat.cast_pow,Nat.cast_ofNat]

def large (P : Record → ℕ → Prop) (A : Record) (k : ℕ) :=
  ∃ n, fairTestBudget n < fairHaar (RR.Mass.event P A (idx k n))

theorem large_test (h : Test P) : Test (large P) := by
  let f (i : ℕ) := idx i.unpair.1 i.unpair.2
  have u : Num f := fun _ => .sum (.sum .right (.sum (.sum .right .left) (.const 1))) (.const 1)
  unfold large
  apply test_ex
  simp only [budget_lt]
  simpa only [Nat.cast_one,RR.Mass.event,f] using
    RR.Mass.threshold_test (h.sub u) (a:=fun _ => 1) (b:=fun i => 2^(i.unpair.2+1))
      (fun _ => .const 1) (fun _ => twoPow (.sum .right (.const 1)))

theorem large_mass (h : Test P)
    (b : ∀ i, (fairHaar.prod fairHaar) (rectangle P y i) ≤ fairTestBudget i)
    (k : ℕ) : fairHaar (RR.Mass.event (large P) (graph y) k) ≤ fairTestBudget k := by
  let S (n : ℕ) := rectangle P y (idx k n)
  let T (n : ℕ) := {x : Tape | fairTestBudget n < fairHaar (Prod.mk x ⁻¹' S n)}
  have eq : RR.Mass.event (large P) (graph y) k = ⋃ n, T n :=
    Set.ext fun w => (mem_iUnion (s:=T) (x:=w)).symm
  rw [eq,← budget_tail]
  apply (measure_iUnion_le _).trans
  apply ENNReal.tsum_le_tsum
  intro n
  apply (ENNReal.mul_le_mul_iff_right (a:=fairTestBudget n)
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))) (by unfold fairTestBudget; finiteness)).mp
  rw [← budget_idx]
  apply le_trans _ (b (idx k n))
  have hs : MeasurableSet (S n) := (rectangle_open h y _).measurableSet
  change _ ≤ (fairHaar.prod fairHaar) (S n)
  rw [Measure.prod_apply hs]
  refine le_trans ?_ (mul_meas_ge_le_lintegral (μ:=fairHaar)
    (measurable_measure_prodMk_left (ν:=fairHaar) hs) (fairTestBudget n))
  apply mul_le_mul_right
  apply measure_mono
  intro x hx
  exact le_of_lt (show fairTestBudget n < fairHaar (Prod.mk x ⁻¹' S n) from hx)

/-- Passing a pair test follows from randomness in the indicated order.
The horizontal exceptional set is enumerated by strict mass comparisons.
One missed horizontal level gives a single index for all vertical levels. -/
theorem pass_rectangle (h : Test P)
    (b : ∀ i, (fairHaar.prod fairHaar) (rectangle P y i) ≤ fairTestBudget i)
    (r : MartinLofRelative y x) (s : MartinLofRelative (join (y,x)) z) :
    ∃ i, (x,z) ∉ rectangle P y i := by
  obtain ⟨k,hk⟩ := (event_uniform (large_test h) (graph_ce y)).misses (large_mass h b) r
  have f : Num (idx k) :=
    fun _ => .sum (.sum .id (.sum (.sum .id (.const k)) (.const 1))) (.const 1)
  have hm (n : ℕ) : fairHaar (RR.Mass.event P (columns (graph y) (graph x)) (idx k n))
      ≤ fairTestBudget n := le_of_not_gt fun p => hk ⟨n,p⟩
  obtain ⟨n,hn⟩ := (event_uniform (h.sub f) (paired_ce y x)).misses hm s
  exact ⟨idx k n,hn⟩

end
end FirstJump.Minima
