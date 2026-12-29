import RR.Field
open MeasureTheory Set
open scoped Classical
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.JPCube (fairHaar)
open RR.Enum RR.Transport RR.Trials RR.Prune
namespace RR.Process
noncomputable section
variable {I : Type} [Fintype I] {m : ℕ} (P : Process I m)

def Reads (W : Record → Record) :=
  Operator W ∧ ∀ g v, v ∉ P.B → walk P.T g v ∉ P.B → ∀ k,
    Nat.pair (Words.code g) k ∈ W (P.H v) ↔ k ∈ P.H (walk P.T g v)

def trial (Y : Record) : ℕ → List I → Ω I m → Record
  | 0, g, _ => {k | Nat.pair (Words.code g) k ∈ Y}
  | n+1, g, x => sample P.F (fun i => trial Y n (i::g)) x

theorem trial_good {W : Record → Record} (h : P.Reads W) {v : Tape} (a : v ∉ P.B)
    (n : ℕ) (g : List I) (l : walk P.T g v ∉ P.B) (x : Ω I m) :
    P.trial (W (P.H v)) n g x = P.H (walk P.T g v) := by
  induction n generalizing g x with
  | zero => exact Set.ext (h.2 g v a l)
  | succ n ih =>
    exact P.good_node _ l (root x).isLt
      (L:=fun i => P.trial (W (P.H v)) n (i::g) (child x i)) fun i t => ih (i::g) t _

def q : ℕ → Tape → ℝ
  | 0, v => if v ∈ P.B then 1 else 0
  | n+1, v => if v ∈ P.B then (∑ i, q n (P.T i v)) / m else 0

theorem q_pos (n : ℕ) (v : Tape) : 0 ≤ P.q n v := by
  induction n generalizing v with
  | zero => rw [q]; split <;> norm_num
  | succ n ih =>
    rw [q]
    split
    · exact div_nonneg (Finset.sum_nonneg fun i _ => ih _) (Nat.cast_nonneg _)
    exact le_rfl

theorem q_meas (n : ℕ) : Measurable (P.q n) := by
  induction n with
  | zero => exact Measurable.ite P.bad measurable_const measurable_const
  | succ n ih =>
    exact Measurable.ite P.bad ((Finset.measurable_sum _ fun i _ =>
      ih.comp (P.shift i).measurable).div_const _) measurable_const

variable [NeZero m]

theorem trial_meas (Y : Record) (n : ℕ) (g : List I) : Measurable (P.trial Y n g) := by
  induction n generalizing g with
  | zero => exact measurable_const
  | succ n ih =>
    exact sample_meas P.op (Y:=fun i => P.trial Y n (i::g)) (fun i => ih _)

def sim (Y : Record) (n : ℕ) (g : List I) := (draws I m).map (P.trial Y n g)

instance sim_prob (Y : Record) (n : ℕ) (g : List I) : IsProbabilityMeasure (P.sim Y n g) :=
  ⟨by rw [sim,Measure.map_apply (P.trial_meas _ _ _) MeasurableSet.univ,
     Set.preimage_univ,measure_univ]⟩

theorem simulation_step (Y : Record) (n : ℕ) (g : List I) {U : Set Record} (p : Positive U) :
    (P.sim Y (n+1) g).real U = probability P.F m (fun i => P.sim Y n (i::g)) U := by
  rw [Measure.real,sim,Measure.map_apply (P.trial_meas _ _ _) p.meas]
  exact sample_mass P.op (Y:=fun i => P.trial Y n (i::g)) (fun i => P.trial_meas _ _ _) p.meas

theorem sim_good {W : Record → Record} (h : P.Reads W) {v : Tape} (a : v ∉ P.B)
    (n : ℕ) (g : List I) (l : walk P.T g v ∉ P.B) :
    P.sim (W (P.H v)) n g = P.law (walk P.T g v) := by
  rw [P.law_on_good _ l,sim,funext (P.trial_good h a n g l)]
  simp

theorem sim_bound {W : Record → Record} (h : P.Reads W) {v : Tape} (a : v ∉ P.B)
    (n : ℕ) (g : List I) {U : Set Record} (p : Positive U) :
    |(P.sim (W (P.H v)) n g).real U - (P.law (walk P.T g v)).real U| ≤
      P.q n (walk P.T g v) := by
  induction n generalizing g U with
  | zero =>
    by_cases b : walk P.T g v ∈ P.B
    · rw [q,ite_eq_left b]
      have bd (μ : Measure Record) [IsProbabilityMeasure μ] : 0 ≤ μ.real U ∧ μ.real U ≤ 1 :=
        ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans (by simp)⟩
      exact abs_sub_le_iff.mpr ⟨sub_le_self _ (bd _).1 |>.trans (bd _).2,
        sub_le_self _ (bd _).1 |>.trans (bd _).2⟩
    rw [P.sim_good h a _ _ b,sub_self,abs_zero]
    exact P.q_pos _ _
  | succ n ih =>
    by_cases b : walk P.T g v ∈ P.B
    · rw [P.simulation_step _ _ _ p,P.fixed_field _ p.meas,q,ite_eq_left b]
      exact product_discrepancy P.op (Nat.pos_of_ne_zero (NeZero.ne m)) p
        (δ:=fun i => P.q n (P.T i (walk P.T g v))) (fun i => P.q_pos n _)
        (fun i _ t => ih (i::g) t)
    rw [P.sim_good h a _ _ b,sub_self,abs_zero]
    exact P.q_pos _ _

end
end RR.Process

namespace RR.Slice
open RR.Generators
noncomputable section
theorem process_of_bank {a : Cube.Point} {f : Tape → Tape} (hf : Measurable f)
    {n m : ℕ} (d : Fintype.card (Letter n) = 8*m) (h : Bank a f n) :
    ∃ P : Process (Letter n) m, P.H = record a f ∧ P.T = action false ∧
      ∃ W, P.Reads W := by
  obtain ⟨B,F,W,b,l,t,o,u,w,q⟩ := h
  let P : Process (Letter n) m := {
    B := B, H := record a f, T := action false
    F := fun s => F (inv s)
    bad := b
    obs := measurable_set_iff.mpr fun i => measurableSet_setOfPred.mp
      (graph_obs (lifted_measurable _ hf) i)
    shift := action_preserving false
    op := fun i => o _
    degree := d
    small := l
    rare := fun v x => by have := t v x; omega
    predict := fun i v y => by rw [u _ _ y,action_inv] }
  exact ⟨P,rfl,rfl,W,(listed_iff _).mp w,q⟩

theorem actual_process (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f) (hi : Invariant f) :
    ∃ P : Process (Letter (2^17)) (2^15), P.H = record a f ∧ P.T = action false ∧
      ∃ W, P.Reads W :=
  process_of_bank hf ((make (2^17) (2^35) (by norm_num) (by norm_num)).d.trans
    (show 2^18 = 8*2^15 by norm_num)) (concrete_bank a hf hi)
end
end RR.Slice
