module
public import SKClockProjection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

abbrev Replicas (n : ℕ) := History n × History n

def nonstaticSq (β : ℝ) (z : Replicas n) := clockVar clock2 (crossQ β z.1 z.2)

def partSq (β : ℝ) (z : Replicas n) :=
  ∫ t, clockVar clock (fun u => crossQ β z.1 z.2 (u,t)) ∂clock

theorem two_clock_tame (β : ℝ) (n : ℕ) :
    Tame (fun z : Replicas n × (ℝ × ℝ) => crossQ β z.1.1 z.1.2 z.2) := by
  refine ⟨?_,1,fun z => cross_cap ..⟩
  unfold crossQ overlap
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  exact ((spin_joint n i).comp (measurable_fst.fst.prodMk
    (measurable_const.mul measurable_snd.fst))).mul
    ((spin_joint n i).comp (measurable_fst.snd.prodMk
      (measurable_const.mul measurable_snd.snd)))

theorem nonstatic_tame (β : ℝ) (n : ℕ) : Tame (nonstaticSq β (n:=n)) :=
  tame_var (two_clock_tame β n) clock2

theorem slice_tame (β : ℝ) (n : ℕ) :
    Tame (fun z : (Replicas n × ℝ) × ℝ => crossQ β z.1.1.1 z.1.1.2 (z.2,z.1.2)) :=
  pair_tame (r:=fun z : (Replicas n × ℝ) × ℝ => (z.1.1,(z.2,z.1.2)))
    (two_clock_tame β n) (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))

theorem part_tame (β : ℝ) (n : ℕ) : Tame (partSq β (n:=n)) :=
  tame_avg (tame_var (slice_tame β n) clock) clock

theorem cross_exchange (β : ℝ) (p q : History n) (u t : ℝ) :
    crossQ β p q (u,t) = crossQ β q p (t,u) := by
  unfold crossQ overlap
  congr 1
  exact sum_congr rfl fun i _ => mul_comm ..

theorem nonstatic_split (β : ℝ) (z : Replicas n) :
    nonstaticSq β z ≤ partSq β z.swap + partSq β z := by
  refine (var_tensor clock clock (tame_row (two_clock_tame β n) z)).trans_eq ?_
  apply congrArg (· + partSq β z)
  exact integral_congr_ae (Eventually.of_forall fun u =>
    congrArg (clockVar clock) (funext fun t => cross_exchange β z.1 z.2 u t))

theorem averaged_part (hn : 0 < n) (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β) :
    let μ := gibbsLoops d Γ β
    (∫ z, partSq β z ∂μ.prod μ) ≤ Γ*β/(3*n) := by
  let μ := gibbsLoops d Γ β
  have i : IsProbabilityMeasure μ := gibbs_probability d hg hb.le
  change (∫ z, partSq β z ∂μ.prod μ) ≤ _
  rw [integral_prod_symm _ (tame_int (part_tame β n))]
  have h : ∀ q : History n, (∫ p, partSq β (p,q) ∂μ) ≤ Γ*β/(3*n) := by
    intro q
    let f := fun (p : History n) (t : ℝ) => clockVar clock (fun u => crossQ β p q (u,t))
    have r : Tame (Function.uncurry f) :=
      pair_tame (r:=fun a : History n × ℝ => ((a.1,q),a.2))
        (tame_var (slice_tame β n) clock) ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    change (∫ p, ∫ t, f p t ∂clock ∂μ) ≤ _
    rw [integral_integral_swap (f:=f) (tame_int r)]
    refine (integral_mono (tame_int (tame_avg (tame_swap r) μ))
      (integrable_const (Γ*β/(3*n))) (fun t => ?_)).trans_eq (by simp)
    exact one_replica_projection hn d (spinPath q (β*t)) hg hb
  exact (integral_mono (tame_int (tame_avg (tame_swap (part_tame β n)) μ))
    (integrable_const _) h).trans_eq (by simp)

-- REPORTS
end SK
end
end
#check SK.two_clock_tame
#print axioms SK.two_clock_tame
#check SK.nonstatic_tame
#print axioms SK.nonstatic_tame
#check SK.slice_tame
#print axioms SK.slice_tame
#check SK.part_tame
#print axioms SK.part_tame
#check SK.cross_exchange
#print axioms SK.cross_exchange
#check SK.nonstatic_split
#print axioms SK.nonstatic_split
#check SK.averaged_part
#print axioms SK.averaged_part
