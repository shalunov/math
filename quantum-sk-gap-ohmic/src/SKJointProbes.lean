module
public import SKIntervalFold

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {ι : Type} [Fintype ι] (x y : ι → ℝ)

def probes (p : History n) := fun i => Q p (x i) (y i)
def approxProbes (hb : 0 < β) (m : ℕ) (z : GridSpace β) :=
  fun i => readQ z (lowerTick hb m (x i)) (lowerTick hb m (y i))

omit [Fintype ι] in
theorem probes_meas (n : ℕ) : Measurable (probes (n := n) x y) :=
  measurable_pi_lambda _ fun _ => Q_meas ..

omit [Fintype ι] in
theorem approx_cont (hb : 0 < β) (m : ℕ) : Continuous (approxProbes x y hb m) :=
  continuous_pi fun _ => read_cont _ _

def offGrid (hb : 0 < β) (n m : ℕ) (δ : ℝ) :=
  {p : History n | δ ≤ dist (probes x y p) (approxProbes x y hb m (observeGrid β p))}

theorem off_meas (hb : 0 < β) (n m : ℕ) (δ : ℝ) :
    MeasurableSet (offGrid x y hb n m δ) :=
  measurableSet_le measurable_const ((probes_meas x y n).dist
    ((approx_cont x y hb m).measurable.comp (observe_grid_meas _ _)))

theorem off_limit (hg : 0 ≤ Γ) (hb : 0 < β) (hx : ∀ i, x i ∈ Icc 0 β)
    (hy : ∀ i, y i ∈ Icc 0 β) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m in atTop, Tendsto (fun n => (annealed n Γ β).real (offGrid x y hb n m δ))
      atTop (𝓝 0) := by
  have t := (((widthD_limit β).const_mul Γ).add_const (δ/8)).const_mul 4
  filter_upwards [t.eventually (gt_mem_nhds (show 4*(Γ*0+δ/8)<δ by linarith))] with m hm
  obtain ⟨c,hc,h⟩ := activity_speed hg hb (widthD β m) (δ/8) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (volume_exp_zero hc (2^m)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine annealed_le hg hb.le (off_meas x y hb n m δ) fun d => ?_
  have := gibbs_probability d hg hb.le
  let r := Γ*widthD β m+δ/8
  let F := fun i : Cell m => tooMany n (Ioc (lo β i) (hi β i)) r
  have g : offGrid x y hb n m δ ≤ᵐ[gibbsLoops d Γ β] (⋃ i, F i) := by
    filter_upwards [closed_history d Γ β] with p hp
    intro ht
    by_contra e
    have cap (a : Cell m) : (Jumps (Ioc (lo β a) (hi β a)) p:ℝ) ≤ n*r :=
      le_of_not_gt (fun w => e (Set.mem_iUnion.mpr ⟨a,w⟩))
    change δ ≤ dist (probes x y p) (approxProbes x y hb m (observeGrid β p)) at ht
    apply ht.not_gt
    refine (dist_pi_lt_iff hd).mpr fun i => ?_
    let u := lowerTick hb m (x i)
    let v := lowerTick hb m (y i)
    rw [Real.dist_eq]
    change |Q p (x i) (y i)-Q p u v| < δ
    have a := cell_change hn p hp.1 (index_spec m (hx i))
      (Set.left_mem_Icc.mpr (endpoints hb _).2.1.le) (cap _) (y i)
    have b := cell_change hn p hp.1 (index_spec m (hy i))
      (Set.left_mem_Icc.mpr (endpoints hb _).2.1.le) (cap _) u
    rw [Q_symm _ _ u,Q_symm _ _ u] at b
    refine (abs_sub_le _ (Q p u (y i)) _).trans_lt ((add_le_add a b).trans_lt ?_)
    exact (show 2*r+2*r = 4*r by ring).trans_lt hm
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae g)).trans
    ((measureReal_iUnion_fintype_le F).trans ?_)
  refine (sum_le_sum (s := Finset.univ) (fun i _ => h n d _ (box_arc hb i))).trans_eq ?_
  simp [Cell]

-- REPORTS
end SK
end
end
#check SK.probes_meas
#print axioms SK.probes_meas
#check SK.approx_cont
#print axioms SK.approx_cont
#check SK.off_meas
#print axioms SK.off_meas
#check SK.off_limit
#print axioms SK.off_limit
