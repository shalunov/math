module
public import SKSampleKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}

variable {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q] {μ : Measure P} [IsProbabilityMeasure μ]

theorem sample_coords (μ : Measure P) [IsProbabilityMeasure μ] {f : Fin m → Fin k}
    (h : Function.Injective f) :
    MeasurePreserving (fun x i => x (f i)) (iidPaths μ k) (iidPaths μ m) := by
  have u : iIndepFun (fun (i : Fin k) (x : Fin k → P) => x i) (iidPaths μ k) :=
    iIndepFun_pi (μ:=fun _ : Fin k => μ) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have v := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (f i)).aemeasurable)).mp (u.precomp h)
  refine ⟨by fun_prop,v.trans ?_⟩
  unfold iidPaths
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin k => μ) (f i)).map_eq

theorem sampled_integral {μ : Measure P} {ν : Measure Q} {f : P → Q}
    (d : MeasurePreserving f μ ν) {g : Q → ℝ} (h : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← d.map_eq,integral_map d.measurable.aemeasurable h.aestronglyMeasurable]

theorem test_coords (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern)
    {f : Fin m → Fin k} (i : Function.Injective f)
    {T : (Fin m → History n) → ℝ} (w : Measurable T) :
    testAvg Γ β γ X a (fun x => T (fun j => x (f j))) = testAvg Γ β γ X a T := by
  apply integral_congr_ae
  filter_upwards [live_ae hg hb hn γ ha X] with z b
  have := b.1
  exact sampled_integral (sample_coords (livePaths Γ β γ X a z) i) w

theorem compact_tame [TopologicalSpace P] [OpensMeasurableSpace P] [CompactSpace P]
    {f : P → ℝ} (u : Continuous f) : Tame f := by
  obtain ⟨c,l⟩ := isCompact_univ.exists_bound_of_continuousOn u.continuousOn
  exact ⟨u.measurable,c,fun x => by rw [← Real.norm_eq_abs];exact l x trivial⟩

def paddedTape (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (m : ℕ) : ProbabilityMeasure ReplicaTape :=
  (show ProbabilityMeasure (Fin m → History n) from
    ⟨replicaMixture hg hb n m γ X a,mix_prob hg hb hn ha γ X m⟩).map
      (overlap_tape_meas β m n).aemeasurable

theorem sample_panel (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern)
    {f : Fin k → ℕ} (i : Function.Injective f) (h : ∀ j, f j < m)
    {F : ReplicaPanel k → ℝ} (u : Tame F) :
    (∫ x, F (subPanel f x) ∂(paddedTape hg hb hn ha γ X m : Measure ReplicaTape)) =
      testAvg (n:=n) Γ β γ X a (fun x => F (overlapPanel β x)) := by
  let b : Fin k → Fin m := fun j => ⟨f j,h j⟩
  have y : Function.Injective b := fun _ _ t => i (congrArg Fin.val t)
  rw [paddedTape,ProbabilityMeasure.toMeasure_map,integral_map (f:=fun x => F (subPanel f x))
    (overlap_tape_meas β m n).aemeasurable (u.1.comp (sub_panel_cont f).measurable).aestronglyMeasurable]
  simp_rw [read_sample f h]
  refine (mix_integral hg hb hn ha γ X ?_).trans
    (test_coords hg hb hn ha γ X y (u.1.comp (overlap_panel_meas β k n)))
  exact pair_tame (r:=fun x : Fin m → History n => overlapPanel β (fun j => x (b j))) u
    ((overlap_panel_meas β k n).comp (by fun_prop))

-- REPORTS
end SK
end
end
#check SK.sample_coords
#print axioms SK.sample_coords
#check SK.sampled_integral
#print axioms SK.sampled_integral
#check SK.test_coords
#print axioms SK.test_coords
#check SK.compact_tame
#print axioms SK.compact_tame
#check SK.sample_panel
#print axioms SK.sample_panel
