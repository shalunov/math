module
public import SKTJoint

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem gap_step_law (β x : ℝ) (h : t ≤ q) :
    MeasurePreserving (fun z => x+cutSigma β t q*z)
      (gaussianReal 0 1) (gaussianReal x (lastVarianceClock β t q)) := by
  have e : incGaussian (cutSigma β t q) = gaussianReal 0 (lastVarianceClock β t q) := by
    unfold incGaussian cutSigma lastVarianceClock
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mk, Real.sq_sqrt (by exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)),
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h))]
  have j : MeasurePreserving (fun z : ℝ => x+z) (incGaussian (cutSigma β t q))
      (gaussianReal x (lastVarianceClock β t q)) := by
    refine ⟨by fun_prop,?_⟩
    rw [e,gaussianReal_map_const_add,zero_add]
  exact j.comp (inc_law _)

theorem gap_eval (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (d : ℝ) (h : t ≤ q) :
    massStep d (cutSigma β t q) (terminalLog Γ β X q) = gapLog Γ β X t q d := by
  funext x
  have a := terminal_meas_one hg hb X q
  rw [← gaussian_branch a,logBranch]
  unfold gapLog gaussianMark
  dsimp only
  rw [sampled_integral (gap_step_law β x h) a,
    sampled_integral (gap_step_law β x h) (g:=fun y => Real.exp (d*terminalLog Γ β X q y))
      (measurable_const.mul a).exp]

theorem gap_cut_limit (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (p : t < z.val)
    (d x : ℝ) :
    Tendsto (fun k => massStep d (cutSigma β t (cutTime t z k))
      (terminalLog Γ β X (cutTime t z k)) x) atTop (𝓝 (gapLog Γ β X t z.val d x)) := by
  have j := cut_limit p
  have v : Tendsto (fun k => cutSigma β t (cutTime t z k)) atTop
      (𝓝 (cutSigma β t z.val)) := ((j.sub_const t).const_mul (β^2)).sqrt
  have a := branch_limit (private_major _ _) (cut_mark_bound hg hb X t z.val
    (s:=z.val) ⟨p.le,le_rfl⟩) (fun k => cut_mark_bound hg hb X _ _ (cut_clock p k))
    (fun y r => terminal_joint_limit hg hb X j ((v.mul_const r).const_add y)) d x
  simp_rw [gaussian_branch (terminal_meas_one hg hb X _)] at a
  rw [← gap_eval hg hb X d p.le]
  exact a

theorem backward_gap [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : AdmissibleTop hb D α z) (X : Kern) (p : t < z.val)
    (o : ∀ y ∈ Set.Ioo t z.val, y ∉ lawSupport α) :
    backwardHeat Γ β X α t = gapLog Γ β X t z.val (lawMass α t) := by
  funext x
  apply tendsto_nhds_unique (backward_mesh hg hb X α t x)
  exact (gap_cut_limit hg hb X p _ x).congr' (Eventually.of_forall fun k =>
    congrFun (backward_cut hg hb a X p o k).symm x)

theorem backward_mean [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : AdmissibleTop hb D α z) (X : Kern) (p : t < z.val)
    (o : ∀ y ∈ Set.Ioo t z.val, y ∉ lawSupport α) (x : ℝ) :
    HasDerivAt (backwardHeat Γ β X α t)
      (printedEarlierMean Γ β X t z.val (lawMass α t) x) x := by
  rw [backward_gap hg hb a X p o]
  exact gap_log_deriv hg hb X _ _ (law_mass_unit _) _

-- REPORTS
end SK
end
end
#check SK.gap_step_law
#print axioms SK.gap_step_law
#check SK.gap_eval
#print axioms SK.gap_eval
#check SK.gap_cut_limit
#print axioms SK.gap_cut_limit
#check SK.backward_gap
#print axioms SK.backward_gap
#check SK.backward_mean
#print axioms SK.backward_mean
