import RR.Cuts
open MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.ClassHitTests (fairHaar_atomless)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open RR.Transport RR.Enum
namespace RR.Cube
noncomputable section
open scoped Classical

def Pos (r : Tape) (x : ℝ) := ∃ j : ℕ, (pre r j : ℝ) + 1 < 4^j * x
def Neg (r : Tape) (x : ℝ) := ∃ j : ℕ, 4^j * x < pre r j

theorem pre_step (r : Tape) (j : ℕ) :
    4 * (pre r j : ℝ) ≤ pre r (j+1) ∧ (pre r (j+1) : ℝ) ≤ 4 * (pre r j : ℝ) + 2 := by
  simp only [pre,tapeNat,Nat.cast_add,Nat.cast_mul]
  cases r j <;> norm_num

theorem disjoint {r : Tape} {x : ℝ} (h : Pos r x) (g : Neg r x) : False := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  rcases le_total i j with l|l
  · have ht : (pre r j : ℝ) + 1 < 4^j*x := by
      clear hj
      induction j,l using Nat.le_induction with
      | base => exact hi
      | succ j _ ih => rw [pow_succ]; linarith [(pre_step r j).2]
    linarith
  have ht : 4^i*x < pre r i := by
    clear hi
    induction i,l using Nat.le_induction with
    | base => exact hj
    | succ i _ ih => rw [pow_succ]; linarith [(pre_step r i).1]
  linarith

theorem tie_unique {r s : Tape} {x : ℝ} (hr : ¬(Pos r x ∨ Neg r x))
    (hs : ¬(Pos s x ∨ Neg s x)) : r = s := by
  have lim (v : Tape) (hv : ¬(Pos v x ∨ Neg v x)) (i : ℕ) :
      (pre v i : ℝ) ≤ 4^i*x ∧ 4^i*x ≤ (pre v i : ℝ)+1 :=
    ⟨le_of_not_gt fun u => hv (.inr ⟨i,u⟩),le_of_not_gt fun u => hv (.inl ⟨i,u⟩)⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have a := lim r hr (n+1)
    have b := lim s hs (n+1)
    simp only [pre,pre_eq ih,tapeNat,Nat.cast_add,Nat.cast_mul] at a b
    cases f : r n <;> cases g : s n <;> try rfl
    all_goals norm_num [f,g] at a b; linarith

theorem no_tie (x : ℝ) : ∀ᵐ r ∂fairHaar, Pos r x ∨ Neg r x := by
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  by_cases h : ∃ s, ¬(Pos s x ∨ Neg s x)
  · obtain ⟨s,hs⟩ := h
    apply measure_mono_null (t:={s}) _ (measure_singleton s)
    exact fun _ u => tie_unique u hs
  exact Filter.Eventually.of_forall fun r => by_contra fun u => h ⟨r,u⟩

def value (a : Point) (i : ℕ) : ℝ := (i.unpair.1 : ℝ) * gap a i.unpair.2

def name (a : Point) (r : Tape) : Tape := fun i =>
  if i.unpair.1 = 0 then r i.unpair.2 else decide (Pos r (value a i))

theorem yes (a : Point) (r : Tape) (k : ℕ) :
    k ∈ cuts a ↔ ∃ n : ℕ, name a r (Nat.pair (n+1) k) = true := by
  simp only [name,value,Nat.unpair_pair,Nat.succ_ne_zero,ite_false,decide_eq_true_eq]
  change 0 < gap a k ↔ _
  constructor
  · intro p
    obtain ⟨n,h⟩ := exists_nat_gt (1 / gap a k)
    refine ⟨n,0,?_⟩
    have u := (div_lt_iff₀ p).mp h
    simp only [pre,Nat.cast_zero,zero_add,pow_zero,one_mul,Nat.cast_add,Nat.cast_one]
    linarith
  rintro ⟨n,j,h⟩
  by_contra! u
  have d := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (↑(n+1 : ℕ) : ℝ) by positivity) u
  have w := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (4:ℝ)^j by positivity) d
  linarith [Nat.cast_nonneg (α:=ℝ) (pre r j)]

theorem reverse (a : Point) (r : Tape) :
    Reduces (columns (cuts a) (graph r)) (graph (name a r)) := by
  apply col_pair
  · let P := fun (X : Record) k => ∃ n, Nat.pair (Nat.pair (n+1) k) 1 ∈ X
    have t : Test P := by
      unfold P
      apply test_ex
      exact test_mem fun _ => .pair (.pair (.sum .right (.const 1)) .left) (.const 1)
    refine ⟨_,t,?_⟩
    ext k
    simp only [P,Set.mem_ofPred_eq,graph_pair,tapeNat]
    rw [yes a r k]
    apply exists_congr; intro n; cases name a r (Nat.pair (n+1) k) <;> decide
  refine ⟨_,test_mem (f:=fun p => Nat.pair (Nat.pair 0 p.unpair.1) p.unpair.2)
    (fun _ => .pair (.pair (.const 0) .left) .right),?_⟩
  ext p
  simp only [Set.mem_ofPred_eq,graph,tapeNat,name,Nat.unpair_pair,ite_true]

end
end RR.Cube
