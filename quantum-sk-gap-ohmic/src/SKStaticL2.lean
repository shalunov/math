module
public import SKReplicaSplit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem two_replica_l2 (hn : 0 < n) (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β) :
    let μ := gibbsLoops d Γ β
    (∫ z, nonstaticSq β z ∂μ.prod μ) ≤ 2*Γ*β/(3*n) := by
  let μ := gibbsLoops d Γ β
  have : IsProbabilityMeasure μ := gibbs_probability d hg hb.le
  have a : Integrable (partSq β) (μ.prod μ) := tame_int (part_tame β n)
  have b : Integrable (fun z => partSq β z.swap) (μ.prod μ) := tame_int (tame_swap (part_tame β n))
  have t := integral_mono (tame_int (μ:=μ.prod μ) (nonstatic_tame β n))
    (b.add a) (nonstatic_split β)
  simp only [Pi.add_apply] at t
  rw [integral_add b a,integral_prod_swap] at t
  have h : (∫ z, partSq β z ∂μ.prod μ) ≤ Γ*β/(3*n) := averaged_part hn d hg hb
  refine t.trans ((add_le_add h h).trans_eq ?_)
  ring

theorem sk_marked_l2 : ∀ {Γ β : ℝ}, 0 < Γ → 0 < β → ∀ n : ℕ, 0 < n → ∀ d : Cube n → ℝ,
  let μ := gibbsLoops d Γ β
  let X := fun z : History n × History n => crossQ β z.1 z.2
  let r := fun z => ∫ y, X z y ∂clock2
  (∫ z, (∫ y, (X z y - r z)^2 ∂clock2) ∂μ.prod μ) ≤ 2*Γ*β/(3*n) := by
  intro Γ β hg hb n hn d
  exact two_replica_l2 hn d hg.le hb

theorem sk_bond_l2 (hn : 0 < n) (J : Bonds n) (hg : 0 ≤ Γ) (hb : 0 < β) :
    let μ := gibbsLoops (potential J) Γ β
    (∫ z, nonstaticSq β z ∂μ.prod μ) ≤ 2*Γ*β/(3*n) :=
  two_replica_l2 hn (potential J) hg hb

theorem nonstatic_nonneg (β : ℝ) (z : Replicas n) : 0 ≤ nonstaticSq β z :=
  integral_nonneg fun _ => sq_nonneg _

theorem nonstatic_unit (β : ℝ) (z : Replicas n) : nonstaticSq β z ≤ 1 := by
  rw [nonstaticSq,var_expand clock2 (f:=crossQ β z.1 z.2) (tame_row (two_clock_tame β n) z),← cross_norm]
  exact (sub_le_self _ (sq_nonneg _)).trans (by
    nlinarith [cross_unit β z.1 z.2,norm_nonneg (Rblock β z.1 z.2)])

-- REPORTS
end SK
end
end
#check SK.two_replica_l2
#print axioms SK.two_replica_l2
#check SK.sk_marked_l2
#print axioms SK.sk_marked_l2
#check SK.sk_bond_l2
#print axioms SK.sk_bond_l2
#check SK.nonstatic_nonneg
#print axioms SK.nonstatic_nonneg
#check SK.nonstatic_unit
#print axioms SK.nonstatic_unit
