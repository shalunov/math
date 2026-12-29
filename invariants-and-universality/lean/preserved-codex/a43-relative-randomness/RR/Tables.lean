import RR.Forward
import RR.Programs
open InvariantsUniversality.InvariantChoice.FiniteSlices
open Set MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_continuous)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteHead
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Transport RR.Enum
namespace RR.Slice
noncomputable section
open scoped Classical
variable {I : Type}

theorem test_exists_fin (s : Finset I) (P : I → Record → ℕ → Prop) (h : ∀ i, Test (P i)) :
    Test (fun X k => ∃ i ∈ s, P i X k) := by
  induction s using Finset.induction_on with
  | empty => simpa using (test_check (p:=fun _ => False) fun _ => ActualTotalRecursiveIn.const _)
  | insert a s _ ih => simpa using (h a).or ih

theorem test_forall_fin (s : Finset I) (P : I → Record → ℕ → Prop) (h : ∀ i, Test (P i)) :
    Test (fun X k => ∀ i ∈ s, P i X k) := by
  induction s using Finset.induction_on with
  | empty => simpa using (test_check (p:=fun _ => True) fun _ => ActualTotalRecursiveIn.const _)
  | insert a s _ ih => simpa using (h a).and ih

def table (T : FiniteIndexTable) (X : Record) : Record :=
  {k | ∃ w : Fin T.1 → Bool, (∀ i : Fin T.1, Nat.pair (2*i.val+1) (w i).toNat ∈ X) ∧
    k ∈ simulate (tag (exprAt (T.2.2 w).val)) X}

theorem table_op (T : FiniteIndexTable) : Operator (table T) := by
  change Test (fun X k => ∃ w : Fin T.1 → Bool,
    (∀ i : Fin T.1, Nat.pair (2*i.val+1) (w i).toNat ∈ X) ∧
    k ∈ simulate (tag (exprAt (T.2.2 w).val)) X)
  apply Test.congr (test_exists_fin Finset.univ
    (fun w X k => (∀ i ∈ (Finset.univ : Finset (Fin T.1)),
      Nat.pair (2*i.val+1) ((w : Fin T.1 → Bool) i).toNat ∈ X) ∧
      k ∈ simulate (tag (exprAt (T.2.2 w).val)) X) ?_)
  · simp
  intro w
  apply Test.and
  · apply test_forall_fin
    intro i
    exact test_mem fun _ => .const _
  exact simulate_op _

theorem table_eq {T : FiniteIndexTable} {r y z : Tape}
    (h : MatchesTape (exprAt (T.run r)) (join (y,r)) z) :
    table T (graph (join (y,r))) = graph z := by
  have bit (i : Fin T.1) (b : Bool) : Nat.pair (2*i.val+1) b.toNat ∈
      graph (join (y,r)) ↔ b = r i := by
    rw [graph_pair]
    have e := congrFun (congrArg Prod.snd (split_join (y,r))) i.val
    change join (y,r) (2*i.val+1) = r i at e
    rw [tapeNat,e]
    exact ⟨Prediction.same_bit,congrArg _⟩
  ext k
  simp only [table,Set.mem_ofPred_eq,bit,simulate_exact]
  constructor
  · rintro ⟨w,hw,e⟩
    rw [show w = (fun i : Fin T.1 => r i.val) from funext hw] at e
    exact evaluates_unique e (h _)
  intro hk
  refine ⟨fun i => r i,fun _ => rfl,?_⟩
  change k.unpair.2 = (z k.unpair.1).toNat at hk
  rw [hk]
  exact h _

theorem choose_program {f g : Tape → Tape} (hf : Measurable f) (hg : Measurable g) :
    ∃ e : Tape → ℕ, Measurable e ∧
      ∀ r, ActualTuringLe (g r) (f r) → MatchesTape (exprAt (e r)) (f r) (g r) := by
  let M (n : ℕ) (r : Tape) := MatchesTape (exprAt n) (f r) (g r)
  let P (n : ℕ) (r : Tape) := M n r ∨ ¬ ∃ j, M j r
  have h (r : Tape) : ∃ n, P n r := by
    by_cases e : ∃ j, M j r
    · obtain ⟨j,hj⟩ := e
      exact ⟨j,.inl hj⟩
    exact ⟨0,.inr e⟩
  have m (n : ℕ) : MeasurableSet {r | M n r} := matchesTape_measurable _ _ hf hg _
  have u (n : ℕ) : MeasurableSet {r | P n r} := by
    have p : MeasurableSet {r | ∃ j, M j r} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion m
    exact (m n).union p.compl
  refine ⟨fun r => Nat.find (h r),measurable_find h u,fun r le => ?_⟩
  obtain ⟨c,hc⟩ := (tape_compiler _ _).mpr le
  exact (Nat.find_spec (h r)).resolve_right (not_not.mpr ⟨exprIndex c,by simpa [M] using hc⟩)

def lifted (a : Cube.Point) (f : Tape → Tape) (r : Tape) := join (f (Cube.name a r),r)
def record (a : Cube.Point) (f : Tape → Tape) (r : Tape) := graph (lifted a f r)

theorem lifted_measurable (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f) :
    Measurable (lifted a f) :=
  join_continuous.measurable.comp ((hf.comp (Cube.name_measurable _)).prodMk measurable_id)

theorem lifted_le (a : Cube.Point) {f : Tape → Tape} (hi : Invariant f) {r t : Tape}
    (e : actualDegree r = actualDegree t)
    (hr : Reduces (graph (Cube.name a r)) (columns (Cube.cuts a) (graph r)))
    (ht : Reduces (graph (Cube.name a t)) (columns (Cube.cuts a) (graph t))) :
    ActualTuringLe (lifted a f t) (lifted a f r) := by
  have k (p q : Tape) (l : ActualTuringLe p q)
      (h : Reduces (graph (Cube.name a p)) (columns (Cube.cuts a) (graph p))) :
      ActualTuringLe (Cube.name a p) (Cube.name a q) :=
    (graph_iff _ _).mp (h.trans ((col_pair (col_left _ _)
      (((graph_iff _ _).mpr l).trans (col_right _ _))).trans (Cube.reverse a q)))
  obtain ⟨u,v⟩ := (actualDegree_eq_iff _ _).mp e
  have s := hi _ _ ((actualDegree_eq_iff _ _).mpr ⟨k r t u hr,k t r v ht⟩)
  exact join_mono ((actualDegree_eq_iff _ _).mp s).2 v

theorem finite_program (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f)
    (hi : Invariant f) {T : Tape → Tape} (ht : MeasurePreserving T fairHaar fairHaar)
    (he : ∀ r, actualDegree r = actualDegree (T r)) {ε : ℝ} (pos : 0 < ε) :
    ∃ F, Operator F ∧ fairHaar {r | F (record a f r) ≠ record a f (T r)} ≤
      ENNReal.ofReal ε := by
  obtain ⟨e,em,ok⟩ := choose_program (lifted_measurable a hf)
    ((lifted_measurable a hf).comp ht.measurable)
  obtain ⟨t,ht'⟩ := measurable_index_approximated_by_finite_table em pos
  refine ⟨_,table_op t,(measure_mono_ae ?_).trans ht'⟩
  have g := (Cube.fixed_name a).2
  filter_upwards [g,ht.quasiMeasurePreserving.ae g] with r hr htr
  intro u h
  have d := ok r (lifted_le a hi (he r) hr.1 htr.1)
  rw [← h] at d
  exact u (table_eq d)

end
end RR.Slice
