import RR.Trials
import RR.Concrete
open MeasureTheory Set Filter
open scoped Classical ENNReal
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.JPCube (fairHaar)
open RR.Enum RR.Transport RR.Trials
namespace RR
noncomputable section

theorem witness_eventually {A : ℕ → Record} (u : Monotone A)
    {U : Set Record} (h : Positive U) (a : (⋃ n, A n) ∈ U) : ∀ᶠ n in atTop, A n ∈ U := by
  obtain ⟨s,t,g⟩ := h _ a
  have k : ∀ᶠ n in atTop, ∀ i : s, i.val ∈ A n := by
    apply eventually_all.mpr
    intro i
    obtain ⟨n,p⟩ := mem_iUnion.mp (t i.property)
    exact (eventually_ge_atTop n).mono fun _ l => u l p
  exact k.mono fun _ b => g _ (fun i v => b ⟨i,v⟩)

variable {I : Type} [Fintype I] {m : ℕ}

theorem outcome_mono {F : I → Record → Record} (f : ∀ i, Operator (F i))
    (m j : ℕ) {x y : I → Record} (u : ∀ i, x i ⊆ y i) :
    outcome F m j x ⊆ outcome F m j y :=
  fun _ a => lt_of_lt_of_le a (count_mono (fun i h => (f i).mono (u i) h))

theorem outcome_union {F : I → Record → Record} (f : ∀ i, Operator (F i))
    (m j : ℕ) (A : ℕ → I → Record) (u : ∀ i, Monotone (fun n => A n i)) :
    outcome F m j (fun i => ⋃ n, A n i) = ⋃ n, outcome F m j (A n) := by
  apply Subset.antisymm
  · intro k a
    have t : ∀ᶠ n in atTop, ∀ i, k ∈ F i (⋃ t, A t i) → k ∈ F i (A n i) := by
      apply eventually_all.mpr
      intro i
      by_cases e : k ∈ F i (⋃ t, A t i)
      · exact (witness_eventually (u i) ((f i).1 k) e).mono fun _ b _ => b
      exact Eventually.of_forall fun _ h => (e h).elim
    obtain ⟨n,b⟩ := t.exists
    exact mem_iUnion.mpr ⟨n,lt_of_lt_of_le a (count_mono b)⟩
  exact iUnion_subset fun n => outcome_mono f m j (fun i => subset_iUnion (fun t => A t i) n)

structure Process (I : Type) [Fintype I] (m : ℕ) where
  B : Set Tape
  H : Tape → Record
  T : I → Tape → Tape
  F : I → Record → Record
  bad : MeasurableSet B
  obs : Measurable H
  shift : ∀ i, MeasurePreserving (T i) fairHaar fairHaar
  op : ∀ i, Operator (F i)
  degree : Fintype.card I = 8*m
  small : fairHaar.real B ≤ 1/256
  rare : ∀ v, v ∉ B → count (fun i => T i v ∈ B) < m
  predict : ∀ i v, T i v ∉ B → F i (H (T i v)) = H v

namespace Process
variable (P : Process I m)

def step (g : Tape → Ω I m → Record) (v : Tape) : Ω I m → Record :=
  sample P.F (fun i => g (P.T i v))

theorem step_meas {g : Tape → Ω I m → Record} (a : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (P.step g)) := by
  have d : Measurable (fun p : Tape × Ω I m => fun i => g (P.T i p.1) (child p.2 i)) :=
    Measurable.of_eval fun i => a.comp
      (((P.shift i).measurable.comp measurable_fst).prodMk ((child_meas i).comp measurable_snd))
  exact (play_meas P.op).comp (d.prodMk ((measurable_pi_apply [none]).comp measurable_snd))

theorem good_node (v : Tape) (h : v ∉ P.B) {j : ℕ} (u : j < m)
    {L : I → Record} (e : ∀ i, P.T i v ∉ P.B → L i = P.H (P.T i v)) :
    outcome P.F m j L = P.H v := by
  apply threshold_exact m j u P.degree (P.rare v h)
  intro i t
  rw [e i t,P.predict i v t]

def trunc : ℕ → Tape → Ω I m → Record
  | 0, v, _ => if v ∈ P.B then ∅ else P.H v
  | n+1, v, x => P.step (trunc n) v x

theorem trunc_meas (n : ℕ) : Measurable (Function.uncurry (P.trunc n)) := by
  induction n with
  | zero =>
    exact (measurable_const.ite (P.bad.preimage measurable_fst) (P.obs.comp measurable_fst))
  | succ n h => exact P.step_meas h

theorem trunc_correct (n : ℕ) (v : Tape) (h : v ∉ P.B) (x : Ω I m) :
    P.trunc n v x = P.H v := by
  induction n generalizing v x with
  | zero => simp [trunc,h]
  | succ n ih =>
    exact P.good_node v h (root x).isLt (L:=fun i => P.trunc n (P.T i v) (child x i))
      fun i t => ih _ t _

theorem trunc_mono (v : Tape) (x : Ω I m) : Monotone (fun n => P.trunc n v x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing v x with
  | zero =>
    by_cases h : v ∈ P.B
    · rw [trunc,ite_eq_left h]
      exact Set.empty_subset _
    rw [P.trunc_correct 0 v h,P.trunc_correct 1 v h]
  | succ n ih =>
    exact outcome_mono P.op m (root x).val
      (x:=fun i => P.trunc n (P.T i v) (child x i))
      (y:=fun i => P.trunc (n+1) (P.T i v) (child x i)) (fun _ => ih _ _)

def result (v : Tape) (x : Ω I m) := ⋃ n, P.trunc n v x

theorem fixed (v : Tape) (x : Ω I m) : P.step P.result v x = P.result v x := by
  rw [step,sample]
  have a := outcome_union P.op m (root x).val
    (fun n i => P.trunc n (P.T i v) (child x i)) (fun _ => P.trunc_mono _ _)
  refine a.trans ?_
  change (⋃ n, P.trunc (n+1) v x) = ⋃ n, P.trunc n v x
  exact Subset.antisymm (iUnion_subset fun n => subset_iUnion (fun n => P.trunc n v x) (n+1))
    (iUnion_subset fun n => (P.trunc_mono v x (Nat.le_succ n)).trans
      (subset_iUnion (fun k => P.trunc (k+1) v x) n))

theorem result_meas : Measurable (Function.uncurry P.result) := by
  apply measurable_set_iff.mpr
  intro i
  apply measurableSet_setOfPred.mp
  change MeasurableSet {p : Tape × Ω I m | i ∈ ⋃ n, P.trunc n p.1 p.2}
  simp only [mem_iUnion,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_setOfPred.mpr ((measurable_set_iff.mp (P.trunc_meas n)) i)

theorem result_at (v : Tape) : Measurable (P.result v) :=
  P.result_meas.comp measurable_prodMk_left

theorem exact_good (v : Tape) (h : v ∉ P.B) (x : Ω I m) : P.result v x = P.H v := by
  simp only [result,fun n => P.trunc_correct n v h x,Set.iUnion_const]

variable [NeZero m]

def law (v : Tape) := (draws I m).map (P.result v)
instance law_prob (v : Tape) : IsProbabilityMeasure (P.law v) :=
  ⟨by rw [law,Measure.map_apply (P.result_at v) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem law_meas {U : Set Record} (h : MeasurableSet U) :
    Measurable (fun v => P.law v U) := by
  have e (v : Tape) : P.law v U = draws I m (Prod.mk v ⁻¹' (Function.uncurry P.result ⁻¹' U)) :=
    Measure.map_apply (P.result_at v) h
  simp_rw [e]
  exact measurable_measure_prodMk_left (h.preimage P.result_meas)

theorem law_on_good (v : Tape) (h : v ∉ P.B) : P.law v = Measure.dirac (P.H v) := by
  rw [law,funext (P.exact_good v h)]
  simp

theorem fixed_field (v : Tape) {U : Set Record} (u : MeasurableSet U) :
    (P.law v).real U = probability P.F m (fun i => P.law (P.T i v)) U := by
  have h := sample_mass P.op (Y:=fun i => P.result (P.T i v)) (fun _ => P.result_at _) u
  change (draws I m).real (P.step P.result v ⁻¹' U) = _ at h
  rw [funext (P.fixed v)] at h
  rw [Measure.real,law,Measure.map_apply (P.result_at v) u]
  exact h

end Process
end
end RR
